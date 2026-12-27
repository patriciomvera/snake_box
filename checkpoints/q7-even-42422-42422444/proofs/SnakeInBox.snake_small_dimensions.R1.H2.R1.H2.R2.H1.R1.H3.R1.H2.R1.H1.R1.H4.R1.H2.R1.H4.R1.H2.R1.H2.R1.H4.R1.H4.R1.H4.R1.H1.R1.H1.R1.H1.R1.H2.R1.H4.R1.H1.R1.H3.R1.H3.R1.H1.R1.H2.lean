import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s17180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144039658134208602) (lf 57349) (lf 57349)) (node (lf 16040452267) (lf 7453376409769309945894) (lf 16040452267) (lf 16040452267)) (lf 57731273252903) (lf 9060384792)) (node (node (lf 253969) (lf 909823886718533640) (lf 253969) (lf 253969)) (lf 140200686117051) (lf 2023651) (lf 737287)) (node (node (lf 48929945346057) (lf 8191075026037589147668) (lf 48929945346057) (lf 48929945346057)) (lf 40136939708425) (lf 3195149) (lf 1026920777309929516)) (node (node (lf 3557138469) (lf 7305658338692754096160) (lf 3557138469) (lf 3557138469)) (lf 46734814781461) (lf 3195205) (lf 105565599039546))) (node (node (node (lf 1138823) (lf 909808493555515400) (lf 1138823) (lf 1138823)) (node (lf 12282388643) (lf 909823888732012592) (lf 12282388643) (lf 12282388643)) (lf 7047274569) (lf 125351036813323)) (node (node (lf 1433735) (lf 999907975236206600) (lf 1433735) (lf 1433735)) (lf 35738356162593) (lf 7986798647) (lf 3490021400)) (node (node (lf 10403094669) (lf 8191246162823429537812) (lf 10403094669) (lf 10403094669)) (lf 119310502125765) (lf 3293463) (lf 125351037141036)) (node (node (lf 1035927981061849222) (lf 828753601907441700) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14161600663) (lf 3424597) (lf 8486403099391829803072))) (node (node (node (lf 2483134469) (lf 738678302235164680) (lf 2483134469) (lf 2483134469)) (node (lf 105015642841239) (lf 891820485338775620) (lf 105015642841239) (lf 105015642841239)) (lf 1957999) (lf 100064618512438)) (node (node (lf 10805715085) (lf 6493920523659648335884) (lf 10805715085) (lf 10805715085)) (lf 13624729795) (lf 136905775325369) (lf 1035933474257109016)) (node (node (lf 4228112407) (lf 909828289865531414) (lf 4228112407) (lf 4228112407)) (lf 1695823) (lf 3457321) (lf 12885426228)) (node (node (lf 32438613270563) (lf 101166076461092) (lf 32438613270563) (lf 32438613270563)) (lf 52232909840411) (lf 3506533) (lf 1144024264971223112))) (node (node (node (lf 1677860873) (lf 765703198936973320) (lf 1677860873) (lf 1677860873)) (node (lf 105015911211163) (lf 972888577166475338) (lf 105015911211163) (lf 105015911211163)) (lf 16040730801) (lf 109960491647048)) (node (node (lf 1220629) (lf 8781388846397831544844) (lf 1220629) (lf 1220629)) (lf 1026930679425286276) (lf 140204243271870) (lf 15435874328)) (node (node (lf 1297054836638023696) (lf 909828290133966874) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 14966972619) (lf 3522869) (lf 1144039658134208564)) (node (node (lf 3288719403) (lf 792724800862027814) (lf 3288719403) (lf 3288719403)) (lf 15369789603) (lf 3187075) (lf 126450682986572)))) (node (node (node (node (lf 548869) (lf 139653278580836) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 7674755353052736733222) (lf 1450033) (lf 1450033)) (lf 135805726941351) (lf 1138712)) (node (node (lf 647199) (lf 12348882952) (lf 647199) (lf 647199)) (lf 105015911309487) (lf 1859763) (lf 15301927012)) (node (node (lf 10330320810210796666888) (lf 7453223277486374420500) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 57730333745223) (lf 3162383) (lf 109956263641132)) (node (node (lf 11074289796) (lf 909828290536620064) (lf 11074289796) (lf 11074289796)) (lf 12544308434414017740820) (lf 3260743) (lf 109963645616186))) (node (node (node (lf 1204363) (lf 747680004065902600) (lf 1204363) (lf 1204363)) (node (lf 1387172460461703204) (lf 1071965575314260038) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 8121032777) (lf 100064618266676)) (node (node (lf 1695919) (lf 111057654333448) (lf 1695919) (lf 1695919)) (lf 106115691389089) (lf 16712130743) (lf 125351036813336)) (node (node (lf 1319061) (lf 8191264177221939052564) (lf 1319061) (lf 1319061)) (lf 118760746303684) (lf 3195163) (lf 125351037190188)) (node (node (lf 2617548809) (lf 8191102056431446442020) (lf 2617548809) (lf 2617548809)) (lf 999917878626533526) (lf 3359067) (lf 12885590080))) (node (node (node (lf 11074117765) (lf 999887084514967560) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322647) (lf 7969903275824812474438) (lf 135802505322647) (lf 135802505322647)) (lf 1648386740299874350) (lf 1035927979182309430)) (node (node (lf 14027071633) (lf 7305577262904345001996) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 1040507) (lf 1026930672914726936)) (node (node (lf 10805829783) (lf 7453376400973216923670) (lf 10805829783) (lf 10805829783)) (lf 7449747535) (lf 3260715) (lf 6040420404)) (node (node (lf 12550791339) (lf 882795693897973796) (lf 12550791339) (lf 12550791339)) (lf 69825364451407) (lf 3285391) (lf 1117002666804412488))) (node (node (node (lf 106507) (lf 882796790993436680) (lf 106507) (lf 106507)) (node (lf 102816283967642) (lf 972891875701358672) (lf 102816283967642) (lf 102816283967642)) (lf 1704112) (lf 1026930675263766600)) (node (node (lf 10000416900) (lf 909804097522712588) (lf 10000416900) (lf 10000416900)) (lf 12027628456416746422278) (lf 3252619) (lf 1144039658134208536)) (node (node (lf 1335331) (lf 7969903251635556663322) (lf 1335331) (lf 1335331)) (lf 16040845519) (lf 3359035) (lf 900819986133090358)) (node (node (lf 3154468903) (lf 909828290939273254) (lf 3154468903) (lf 3154468903)) (lf 1876069) (lf 3416479) (lf 1117018059967332428)))) (node (node (node (node (lf 286739) (lf 747674506507681800) (lf 286739) (lf 286739)) (node (lf 12953460911) (lf 936839988938145830) (lf 12953460911) (lf 12953460911)) (lf 1108016365720846502) (lf 5100634123)) (node (node (lf 1187975) (lf 104460584468488) (lf 1187975) (lf 1187975)) (lf 140200551866527) (lf 958565) (lf 16644104312)) (node (node (lf 10404369013426501148682) (lf 7453232284685629177876) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 44535120437257) (lf 3293455) (lf 5637767212)) (node (node (lf 125355399856260) (lf 891800694129475616) (lf 125355399856260) (lf 125355399856260)) (lf 14564352151) (lf 3195211) (lf 12482871354))) (node (node (node (lf 1597587) (lf 936831191234035720) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 111063023288394) (lf 1499191) (lf 1499191)) (lf 15235375275) (lf 425995)) (node (node (lf 2214731789) (lf 118754235842568) (lf 2214731789) (lf 2214731789)) (lf 1597507) (lf 2023655) (lf 125351036878872)) (node (node (lf 1302559) (lf 7453205264187376533526) (lf 1302559) (lf 1302559)) (lf 113263322349706) (lf 3178785) (lf 1035953265466703916)) (node (node (lf 7046750217) (lf 7010528450110397169700) (lf 7046750217) (lf 7046750217)) (lf 1777753) (lf 3244383) (lf 139650862661696))) (node (node (node (lf 13221798021) (lf 792723697592205320) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 936857581124190278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2089199) (lf 1026922978950807610)) (node (node (lf 1812111379) (lf 8191020978444014092300) (lf 1812111379) (lf 1812111379)) (lf 55531042086981) (lf 208915397509228) (lf 139646433067032)) (node (node (lf 12819095707) (lf 909809595080851478) (lf 12819095707) (lf 12819095707)) (lf 6375989319) (lf 3440941) (lf 125351037190196)) (node (node (lf 24741897609229) (lf 8191264186018032074788) (lf 24741897609229) (lf 24741897609229)) (lf 17114587343) (lf 3359091) (lf 1144024264971337800))) (node (node (node (lf 1155211) (lf 999890383049900040) (lf 1155211) (lf 1155211)) (lf 69823350956087) (lf 974899) (lf 136348770959436)) (node (node (lf 10256632915856673923078) (lf 7453160227091591118868) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 12027736546106338197510) (lf 3547567) (lf 109955995041836)) (node (node (lf 11476967587) (lf 6125057710773940551712) (lf 11476967587) (lf 11476967587)) (lf 12396576851988690042896) (lf 3277119) (lf 12214501430)) (node (node (lf 7449468967) (lf 101166210678822) (lf 7449468967) (lf 7449468967)) (lf 107598678076771388835266596) (lf 3539325) (lf 15301640276)))) (node (node (node (node (lf 1138821) (lf 720657306387382280) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 101166881767472) (lf 3691421747) (lf 3691421747)) (lf 66527500755045) (lf 9328869420)) (node (node (lf 1302667) (lf 107759119400968) (lf 1302667) (lf 1302667)) (lf 9371810785588751483038) (lf 8121147495) (lf 1144039658134208523)) (node (node (lf 837756402512576650) (lf 7453340371076686266388) (lf 837756402512576650) (lf 837756402512576650)) (lf 48933703852041) (lf 3162391) (lf 136347495530540)) (node (node (lf 6912663591) (lf 909815092638990368) (lf 6912663591) (lf 6912663591)) (lf 16577667271) (lf 3211601) (lf 126456320278586))) (node (node (node (lf 1409359877) (lf 747682203089190920) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 7969903271426765963326) (lf 105015777091751) (lf 105015777091751)) (lf 15168258218) (lf 126453166161972)) (node (node (lf 5435957257) (lf 5903624713299868942348) (lf 5435957257) (lf 5435957257)) (lf 13356277955) (lf 13872496543863466164312) (lf 1026920777309929496)) (node (node (lf 6375612447) (lf 828753600967917590) (lf 6375612447) (lf 6375612447)) (lf 44535388872717) (lf 3227943) (lf 1026920777309929524)) (node (node (lf 7046832137) (lf 7453277329477995986980) (lf 7046832137) (lf 7046832137)) (lf 66526426767385) (lf 3514795) (lf 13422395464))) (node (node (node (lf 581639) (lf 891802890870751240) (lf 581639) (lf 581639)) (node (lf 136352328261814) (lf 7969930299621600002122) (lf 136352328261814) (lf 136352328261814)) (lf 17114718415) (lf 1026926277485690944)) (node (node (lf 12013723795) (lf 6125057699778824273932) (lf 12013723795) (lf 12013723795)) (lf 125907571875973) (lf 14093884496544902529086) (lf 126450682986520)) (node (node (lf 14966841503) (lf 6272631660065350516762) (lf 14966841503) (lf 14966841503)) (lf 14027448519) (lf 3391797) (lf 16643981364)) (node (node (lf 11068532859376786292748) (lf 828755801064947750) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 6913040483) (lf 3408249) (lf 139651399532616))) (node (node (node (lf 9887652990688889487364) (lf 891806189405683720) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 96114251522628260181950494) (lf 811091) (lf 1138772)) (node (node (lf 18143619768341) (lf 6125039689778361270292) (lf 18143619768341) (lf 18143619768341)) (lf 1646665) (lf 3227913) (lf 426028)) (node (node (lf 12013854883) (lf 8191093047033168429088) (lf 12013854883) (lf 12013854883)) (lf 114912791167120) (lf 3408193) (lf 126456051843126)) (node (node (lf 12819243183) (lf 855775195645329446) (lf 12819243183) (lf 12819243183)) (lf 15369781412) (lf 3441023) (lf 1035953265466703956))))) (node (node (node (node (node (lf 90117) (lf 1144050653250650202) (lf 90117) (lf 90117)) (node (lf 12819226791) (lf 7674737338654227218470) (lf 12819226791) (lf 12819226791)) (lf 61029808136231) (lf 9328869400)) (node (node (lf 385041) (lf 96764002959368) (lf 385041) (lf 385041)) (lf 140200686117047) (lf 2023635) (lf 737291)) (node (node (lf 18143619751945) (lf 720657311219318804) (lf 18143619751945) (lf 18143619751945)) (lf 48933703852103) (lf 3244301) (lf 12482723884)) (node (node (lf 6778363941) (lf 7453232291282698944544) (lf 6778363941) (lf 6778363941)) (lf 48933972254741) (lf 3162439) (lf 900822185156345914))) (node (node (node (lf 1204359) (lf 999880487445102600) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 909831590682116158) (lf 12282388627) (lf 12282388627)) (lf 66527500738633) (lf 125353654517804)) (node (node (lf 1695879) (lf 108858631045128) (lf 1695879) (lf 1695879)) (lf 175926223028272) (lf 17114800375) (lf 5100634136)) (node (node (lf 1269909) (lf 891794097059708948) (lf 1269909) (lf 1269909)) (lf 119311039013063) (lf 3326231) (lf 126450682986540)) (node (node (lf 1035927981531652230) (lf 7010510435711887654948) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16577716423) (lf 3490133) (lf 1026926274868248640))) (node (node (node (lf 4630618117) (lf 747685501624123400) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 936856481612562500) (lf 100617327796375) (lf 100617327796375)) (lf 69826438291535) (lf 12214919222)) (node (node (lf 11879456909) (lf 828743704692031500) (lf 11879456909) (lf 11879456909)) (lf 15235342531) (lf 16712122584) (lf 109956263641112)) (node (node (lf 6375596055) (lf 7453340372176197894166) (lf 6375596055) (lf 6375596055)) (lf 5436465227) (lf 3162411) (lf 1026926274868150324)) (node (node (lf 90067113590792198824411146) (lf 7453340379872779288612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12765696389844703002698) (lf 3539301) (lf 13422461000))) (node (node (node (lf 4899151881) (lf 792724797103849480) (lf 4899151881) (lf 4899151881)) (node (lf 104466155454634) (lf 8781623067663315697738) (lf 104466155454634) (lf 104466155454634)) (lf 1949904) (lf 13422878792)) (node (node (lf 46732801155093) (lf 828753600296828940) (lf 46732801155093) (lf 46732801155093)) (lf 125357547602052) (lf 140204243140798) (lf 16643981336)) (node (node (lf 1297071879269629976) (lf 7453340374375221149722) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 16040714443) (lf 3359031) (lf 102266795671606)) (node (node (lf 3288719399) (lf 855785095410728998) (lf 3288719399) (lf 3288719399)) (lf 1892579) (lf 3219847) (lf 125351037190220)))) (node (node (node (node (lf 155659) (lf 139653412798566) (lf 155659) (lf 155659)) (node (lf 3288719405) (lf 7969903258232626429990) (lf 3288719405) (lf 3288719405)) (lf 131407143297191) (lf 125353386082328)) (node (node (lf 647215) (lf 891817184522125320) (lf 647215) (lf 647215)) (lf 105015911309471) (lf 1728691) (lf 15301959780)) (node (node (lf 1269787) (lf 738671709728833556) (lf 1269787) (lf 1269787)) (lf 48933166964745) (lf 3211535) (lf 109956800512044)) (node (node (lf 15302172834) (lf 7453340377673756033056) (lf 15302172834) (lf 15302172834)) (lf 12544308436063486509076) (lf 3293511) (lf 8412616119798322495546))) (node (node (node (lf 1335435) (lf 882787994900283400) (lf 1335435) (lf 1335435)) (node (lf 1387172460461703188) (lf 936859785516154954) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16040878283) (lf 102263909990452)) (node (node (lf 7600842271574581133446) (lf 1071967769371164680) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115691323553) (lf 17114783975) (lf 126450682658840)) (node (node (lf 1319053) (lf 909808495569223700) (lf 1319053) (lf 1319053)) (lf 1663051) (lf 3244315) (lf 15301640236)) (node (node (lf 7046750245) (lf 747687705076613156) (lf 7046750245) (lf 7046750245)) (lf 1108004269683425430) (lf 3391835) (lf 1035933474257272896))) (node (node (node (lf 13221601413) (lf 87967909806088) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925158) (lf 8191264204709729747014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13503584176538181550126) (lf 864793392365174842)) (node (node (lf 14027202705) (lf 7453151215494289850380) (lf 14027202705) (lf 14027202705)) (lf 46734412161093) (lf 1007707) (lf 5637767192)) (node (node (lf 12819112095) (lf 7674755344256643710998) (lf 12819112095) (lf 12819112095)) (lf 5302214727) (lf 3309867) (lf 622644)) (node (node (lf 12550758563) (lf 7453376408669798318116) (lf 12550758563) (lf 12550758563)) (lf 1576312102422429726) (lf 3309935) (lf 1144024264971288648))) (node (node (node (lf 221195) (lf 891803990382395400) (lf 221195) (lf 221195)) (node (lf 855786745484361882) (lf 1071978764487688286) (lf 855786745484361882) (lf 855786745484361882)) (lf 1007735) (lf 1035937874518523976)) (node (node (lf 1237015) (lf 5903633724897170210836) (lf 1237015) (lf 1237015)) (lf 98531217785703672605851654) (lf 3318163) (lf 1144040757645852696)) (node (node (lf 2885984291) (lf 8191264180520473935898) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 3522875) (lf 109963377180726)) (node (node (lf 4228243499) (lf 936849888703545382) (lf 4228243499) (lf 4228243499)) (lf 107598678076773038304280644) (lf 3441021) (lf 1144039658134208588)))) (node (node (node (node (lf 548883) (lf 855760899175186440) (lf 548883) (lf 548883)) (node (lf 12953460881) (lf 999890383721447462) (lf 12953460881) (lf 12953460881)) (lf 1108012517094375590) (lf 5637505035)) (node (node (lf 1302673) (lf 891820483057057800) (lf 1302673) (lf 1302673)) (lf 140200551833775) (lf 958549) (lf 16643981323)) (node (node (lf 85232590957989897410068490) (lf 8191102047635353419796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 48933166948361) (lf 3326223) (lf 6040420396)) (node (node (lf 15302172804) (lf 7674755349754201849888) (lf 15302172804) (lf 15302172804)) (lf 14967054535) (lf 3391821) (lf 12482936890))) (node (node (node (lf 1597603) (lf 999881586956746760) (lf 1597603) (lf 1597603)) (node (lf 34638307581975) (lf 7453376422963449479230) (lf 34638307581975) (lf 34638307581975)) (lf 15973761226) (lf 1138740)) (node (node (lf 5435957261) (lf 122052770775048) (lf 5435957261) (lf 5435957261)) (lf 4765294659) (lf 16577781943) (lf 100060658843672)) (node (node (lf 2214846491) (lf 720658410730946582) (lf 2214846491) (lf 2214846491)) (lf 44535388921925) (lf 3211553) (lf 1117018059967332396)) (node (node (lf 3288637449) (lf 828759099465662500) (lf 3288637449) (lf 3288637449)) (lf 66526426865737) (lf 3277151) (lf 8486529200181396406336))) (node (node (node (lf 73735) (lf 101166075904008) (lf 73735) (lf 73735)) (node (lf 136902151184567) (lf 972886378143219782) (lf 136902151184567) (lf 136902151184567)) (lf 1958095) (lf 1035930178205564986)) (node (node (lf 1812127763) (lf 666609717644263436) (lf 1812127763) (lf 1812127763)) (lf 97926090784102505085681668) (lf 2089087) (lf 6040485912)) (node (node (lf 14966579355) (lf 8781559988681230073878) (lf 14966579355) (lf 14966579355)) (lf 7449731143) (lf 3457325) (lf 126450683035700)) (node (node (lf 26941055082509) (lf 909817291662245924) (lf 26941055082509) (lf 26941055082509)) (lf 17114587295) (lf 3506547) (lf 125357748158536))) (node (node (node (lf 1269899) (lf 91266444738568) (lf 1269899) (lf 1269899)) (lf 69823216705591) (lf 1007715) (lf 139646433067019)) (node (node (lf 10256632915856606773254) (lf 675621314945531924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 127007486189767) (lf 3383707) (lf 5100699692)) (node (node (lf 12013838499) (lf 7010501426313609642016) (lf 12013838499) (lf 12013838499)) (lf 1513254010252492816) (lf 3309887) (lf 12214550582)) (node (node (lf 7449600047) (lf 1071957877524906022) (lf 7449600047) (lf 7449600047)) (lf 107598678076773038304034852) (lf 3359103) (lf 15435874388)))) (node (node (node (node (lf 1204357) (lf 738671705165299720) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 882802290967740464) (lf 3959857203) (lf 3959857203)) (lf 57731273498697) (lf 1105964)) (node (node (lf 1433739) (lf 909835981346619400) (lf 1433739) (lf 1433739)) (lf 9371810785588483047582) (lf 8121147447) (lf 1144039659006836836)) (node (node (lf 10805797013) (lf 8191210134026410508308) (lf 10805797013) (lf 10805797013)) (lf 57729796874249) (lf 3211543) (lf 139646433067052)) (node (node (lf 88859811120685952352403462) (lf 8781559994178788212768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14564253847) (lf 3244369) (lf 136351925076026))) (node (node (node (lf 2483101701) (lf 855768595756695560) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 8191264200311683235902) (lf 105015777091735) (lf 105015777091735)) (lf 7315693645) (lf 139646432870411)) (node (node (lf 3288604689) (lf 6051198665889813790732) (lf 3288604689) (lf 3288604689)) (lf 13624713411) (lf 1693419988264583272) (lf 1035927976698888216)) (node (node (lf 2080595991) (lf 7453232285785140805654) (lf 2080595991) (lf 2080595991)) (lf 12249124497688531386436) (lf 3260711) (lf 12482723892)) (node (node (lf 1333122666856742920) (lf 792723701350400036) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 12691900403601361141784) (lf 3391845) (lf 1026930672914759752))) (node (node (node (lf 1237127) (lf 909817289648668680) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 8191291228506517274698) (lf 1531963) (lf 1531963)) (lf 17114718383) (lf 1035933476740448320)) (node (node (lf 12013756563) (lf 6493992581253686394892) (lf 12013756563) (lf 12013756563)) (lf 125357748953282) (lf 14093884496544902398014) (lf 139646433132568)) (node (node (lf 8191210140627843104918) (lf 6493992588950267789338) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14966989007) (lf 3424565) (lf 17046683700)) (node (node (lf 11068532857727317475340) (lf 7453250308979743342630) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15504023779) (lf 3449251) (lf 6040485964))) (node (node (node (lf 9887797105876965343236) (lf 909820588183601160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 106115691405495) (lf 811059) (lf 125351037141003)) (node (node (lf 13745439023113) (lf 6493974571253223391252) (lf 13745439023113) (lf 13745439023113)) (lf 44535120453701) (lf 3260681) (lf 136347495333932)) (node (node (lf 15235080355) (lf 738678306798600224) (lf 15235080355) (lf 15235080355)) (lf 1728595) (lf 3440961) (lf 8486529194683838267446)) (node (node (lf 16040468655) (lf 7305793449980110340134) (lf 16040468655) (lf 16040468655)) (lf 1892455) (lf 3539327) (lf 1144039658134208596))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (node (lf 16040452263) (lf 8191246172719034187814) (lf 16040452263) (lf 16040452263)) (lf 108203214782563847118798886) (lf 1105944)) (node (node (lf 647185) (lf 108863999754248) (lf 647185) (lf 647185)) (lf 140200686117039) (lf 2023603) (lf 1138778)) (node (node (lf 48929945329673) (lf 6125057704176870785044) (lf 48929945329673) (lf 48929945329673)) (lf 57729796874311) (lf 3293453) (lf 1026922976333217836)) (node (node (lf 6778429477) (lf 747685506053357600) (lf 6778429477) (lf 6778429477)) (lf 12544308436063486623812) (lf 3211591) (lf 900822185693216826))) (node (node (node (lf 1335431) (lf 81370839941128) (lf 1335431) (lf 1335431)) (node (lf 12550824099) (lf 909835988728627270) (lf 12550824099) (lf 12550824099)) (lf 8121032805) (lf 126453166161964)) (node (node (lf 1433759) (lf 936859778536783880) (lf 1433759) (lf 1433759)) (lf 175926223028256) (lf 16712130791) (lf 5637505048)) (node (node (lf 1269901) (lf 7674755343157132083220) (lf 1269901) (lf 1269901)) (lf 119311039013061) (lf 3490073) (lf 139646433132588)) (node (node (lf 8486322024707295297670) (lf 7453232293481722200100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966907031) (lf 3539285) (lf 1035933474257207360))) (node (node (node (lf 4630683653) (lf 891800691847462920) (lf 4630683653) (lf 4630683653)) (node (lf 105015642742935) (lf 1071964470836527172) (lf 105015642742935) (lf 105015642742935)) (lf 69826438291503) (lf 12214951990)) (node (node (lf 14026940557) (lf 7010429357724455305228) (lf 14026940557) (lf 14026940557)) (lf 14161633475) (lf 16712122552) (lf 109956800512024)) (node (node (lf 6375858207) (lf 7674728322658879438870) (lf 6375858207) (lf 6375858207)) (lf 5436465223) (lf 3195179) (lf 13422362676)) (node (node (lf 10994466657705893576714) (lf 8191210142822503530532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12765696388194831515674) (lf 3424615) (lf 1026930672914825288))) (node (node (node (lf 79791760533807327459983364) (lf 101166210138120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 104466155454618) (lf 999910174930747466) (lf 104466155454618) (lf 104466155454618)) (lf 1949872) (lf 13422362635)) (node (node (lf 10182836929063844724740) (lf 7453232280287582666764) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 125357748953220) (lf 1148553160883421374) (lf 17046683672)) (node (node (lf 12953329809) (lf 7453376403172240179226) (lf 12953329809) (lf 12953329809)) (lf 14966972615) (lf 3424567) (lf 8412553067204515938358)) (node (node (lf 4228259887) (lf 882806693175001126) (lf 4228259887) (lf 4228259887)) (lf 1859779) (lf 3375485) (lf 15301640268)))) (node (node (node (node (lf 286731) (lf 9371981942711529554020) (lf 286731) (lf 286731)) (node (lf 4362477613) (lf 8191264187117543702566) (lf 4362477613) (lf 4362477613)) (lf 135805189808295) (lf 126452897726488)) (node (node (lf 81605370723245044590002182) (lf 909831583300042760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 140200551866551) (lf 135255098540210) (lf 15436144742)) (node (node (lf 10404224882845061103626) (lf 6494001592850987663380) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 57729259986953) (lf 3244303) (lf 13422362668)) (node (node (lf 125355399856260) (lf 882793494874718240) (lf 125355399856260) (lf 125355399856260)) (lf 14967054547) (lf 3342663) (lf 8486403096093294919738))) (node (node (node (lf 1597579) (lf 891795194289242120) (lf 1597579) (lf 1597579)) (node (lf 11363716796102272647188) (lf 972888582535184458) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16040878251) (lf 109960223064116)) (node (node (lf 1187857) (lf 972891874627551240) (lf 1187857) (lf 1187857)) (lf 106115288670369) (lf 2089207) (lf 139646432804888)) (node (node (lf 1220749) (lf 999880488116797460) (lf 1220749) (lf 1220749)) (lf 99739700883462732043010058) (lf 3277083) (lf 15435874348)) (node (node (lf 3288653833) (lf 8781397866791225835556) (lf 3288653833) (lf 3288653833)) (lf 1108007568620961942) (lf 3440987) (lf 12885639232))) (node (node (node (lf 11074183301) (lf 747687700647411720) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925142) (lf 8781560015069509140550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13503584176538181550126) (lf 102263910137914)) (node (node (lf 1204243) (lf 7674512144379207122956) (lf 1204243) (lf 1204243)) (lf 55530505183301) (lf 1007675) (lf 6040420376)) (node (node (lf 14966595743) (lf 7969903249436533407766) (lf 14966595743) (lf 14966595743)) (lf 6375989323) (lf 3326251) (lf 125351037075508)) (node (node (lf 837765199679471754) (lf 7674737337554715590692) (lf 837765199679471754) (lf 837765199679471754)) (lf 1576329145188204574) (lf 3342703) (lf 13422510152))) (node (node (node (lf 352267) (lf 909818389160312840) (lf 352267) (lf 352267)) (lf 1564735) (lf 974947) (lf 1138764)) (node (node (lf 84022336846697872777953286) (lf 6051207677487115059220) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12027736542807803314182) (lf 3350935) (lf 100059182432300)) (node (node (lf 2886000675) (lf 909811794104107034) (lf 2886000675) (lf 2886000675)) (lf 44535523156041) (lf 3162431) (lf 8486403093894271664182)) (node (node (lf 7449468971) (lf 972878685722574886) (lf 7449468971) (lf 7449468971)) (lf 107598678076773038304280612) (lf 3473789) (lf 737364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 891789696731021320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105564995960976) (lf 8781650069469870669862) (lf 105564995960976) (lf 105564995960976)) (lf 1108016365720617126) (lf 9328820268)) (node (node (lf 1433745) (lf 936856480001851400) (lf 1433745) (lf 1433745)) (lf 140200551833759) (lf 958517) (lf 1035953267949748324)) (node (node (lf 12550660251) (lf 747678908983590932) (lf 12550660251) (lf 12550660251)) (lf 57729259970569) (lf 3178773) (lf 622636)) (node (node (lf 1368103) (lf 7969903254934091546656) (lf 1368103) (lf 1368103)) (lf 16577716441) (lf 3490125) (lf 1026922976333479994))) (node (node (node (lf 7158066364012550996100) (lf 82470351585288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503578662) (lf 891817186803892286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15973761194) (lf 125353654517812)) (node (node (lf 2214731785) (lf 5534689831825006821388) (lf 2214731785) (lf 2214731785)) (lf 5033730115) (lf 2023607) (lf 100061195714584)) (node (node (lf 2214846487) (lf 6272631657866327261206) (lf 2214846487) (lf 2214846487)) (lf 44535388921869) (lf 3244321) (lf 1144039658134208556)) (node (node (lf 7046832165) (lf 7010555471708161441828) (lf 7046832165) (lf 7046832165)) (lf 48933972287513) (lf 3318163) (lf 109956800544840))) (node (node (node (lf 188423) (lf 855774093314916360) (lf 188423) (lf 188423)) (node (lf 12886417590) (lf 999907975907491910) (lf 12886417590) (lf 12886417590)) (lf 1958063) (lf 1144016569262653498)) (node (node (lf 10134659219) (lf 8781316788803793485836) (lf 10134659219) (lf 10134659219)) (lf 97926681115941660810297348) (lf 69826438225983) (lf 688152)) (node (node (lf 12819095703) (lf 999881587628425238) (lf 12819095703) (lf 12819095703)) (lf 7449862223) (lf 3522861) (lf 15301640244)) (node (node (lf 11068262641749675245580) (lf 8781559996377811468324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 139652943691934) (lf 3252619) (lf 126457259802696))) (node (node (node (lf 1400971) (lf 1071947978161569800) (lf 1400971) (lf 1400971)) (lf 96111964126363120197550110) (lf 1007699) (lf 9328869460)) (node (node (lf 12282159251) (lf 7453178241490100633620) (lf 12282159251) (lf 12282159251)) (lf 15503794375) (lf 3178761) (lf 5637570604)) (node (node (lf 15235063971) (lf 7305649331493499338784) (lf 15235063971) (lf 15235063971)) (lf 14027448521) (lf 3326271) (lf 1026920777310224438)) (node (node (lf 11879702699) (lf 7305766428382346068006) (lf 11879702699) (lf 11879702699)) (lf 125909316706469) (lf 3383707) (lf 16643981396)))) (node (node (node (node (lf 1335429) (lf 747678904554258440) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 7674737344151785357360) (lf 3959873587) (lf 3959873587)) (lf 7047274597) (lf 360459)) (node (node (lf 1695883) (lf 936857579513495560) (lf 1695883) (lf 1695883)) (lf 9371806279240076607646) (lf 8523800679) (lf 1117019160754192486)) (node (node (lf 10805797005) (lf 882786897804951572) (lf 10805797005) (lf 10805797005)) (lf 57730333745161) (lf 3227927) (lf 6040485932)) (node (node (lf 819750800901554310) (lf 6272640672762163413028) (lf 819750800901554310) (lf 819750800901554310)) (lf 16577667223) (lf 3342673) (lf 139650460008506))) (node (node (node (lf 4630585349) (lf 891797393312530440) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 909831585313407038) (lf 101717107859607) (lf 101717107859607)) (lf 7315693613) (lf 837769595577647158)) (node (node (lf 5436088337) (lf 6124985642184786214924) (lf 5436088337) (lf 5436088337)) (lf 14161584323) (lf 1693419988264583256) (lf 12482723864)) (node (node (lf 4228112411) (lf 8191102048734865047574) (lf 4228112411) (lf 4228112411)) (lf 12249124497688531386380) (lf 3309863) (lf 1026922976333217844)) (node (node (lf 1333122667527831560) (lf 882806693040783396) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 16711885001) (lf 3424613) (lf 1035937872303718472))) (node (node (node (lf 1368199) (lf 936838887815544840) (lf 1368199) (lf 1368199)) (node (lf 34638576050203) (lf 936859780147445834) (lf 34638576050203) (lf 34638576050203)) (lf 17114718439) (lf 109960491532360)) (node (node (lf 14161240211) (lf 7010501415318493364236) (lf 14161240211) (lf 14161240211)) (lf 109964384813188) (lf 140203773386943) (lf 737304)) (node (node (lf 1318945) (lf 828753601236353050) (lf 1318945) (lf 1318945)) (lf 16040730831) (lf 3473717) (lf 1035953265466703924)) (node (node (lf 11068532859376786243596) (lf 828759099599880230) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1876195) (lf 3473785) (lf 688204))) (node (node (node (lf 81000834017446539126980612) (lf 101166881308680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 106115691405487) (lf 679987) (lf 126452897726548)) (node (node (lf 48929945346069) (lf 7010483405318030360596) (lf 48929945346069) (lf 48929945346069)) (lf 48933166964805) (lf 3326217) (lf 139646432870444)) (node (node (lf 15235113123) (lf 8781388857392947822624) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 3522881) (lf 9371972910223507357750)) (node (node (lf 11745452199) (lf 7453367402570055188518) (lf 11745452199) (lf 11745452199)) (lf 61029942616135) (lf 9328492568) (lf 16643981402))))) (node (node (node (node (node (lf 286725) (lf 136354743648356) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 891803992664358950) (lf 16040583343) (lf 16040583343)) (lf 127008828350631) (lf 196619)) (node (node (lf 385055) (lf 111063023042568) (lf 385055) (lf 385055)) (lf 140200686117023) (lf 1859795) (lf 125351037190155)) (node (node (lf 48930482233353) (lf 7010501419716539875348) (lf 48930482233353) (lf 48930482233353)) (lf 44535120453641) (lf 3326221) (lf 1026926274868150316)) (node (node (lf 55528894341157) (lf 7453250305681208459296) (lf 55528894341157) (lf 55528894341157)) (lf 12544308436063486623764) (lf 3227975) (lf 900822186095870010))) (node (node (node (lf 1597575) (lf 738672804676943880) (lf 1597575) (lf 1597575)) (node (lf 12550824083) (lf 108864000032838) (lf 12550824083) (lf 12550824083)) (lf 7047258185) (lf 136348770959404)) (node (node (lf 1695903) (lf 999910174259494920) (lf 1695903) (lf 1695903)) (lf 106115691389105) (lf 2040055) (lf 6040158232)) (node (node (lf 10805747853) (lf 7969903248337021779988) (lf 10805747853) (lf 10805747853)) (lf 972891882211819716) (lf 3162395) (lf 737324)) (node (node (lf 3288653861) (lf 7674593222366639472676) (lf 3288653861) (lf 3288653861)) (lf 16577716375) (lf 3277145) (lf 1116998268757835840))) (node (node (node (lf 10000375941) (lf 909815090625380360) (lf 10000375941) (lf 10000375941)) (node (lf 135802505322663) (lf 7674755370644922777670) (lf 135802505322663) (lf 135802505322663)) (lf 1648378493358686254) (lf 1035927978913873974)) (node (node (lf 11879587985) (lf 7231790286609372577804) (lf 11879587985) (lf 11879587985)) (lf 15235375299) (lf 136905708208312) (lf 13422362648)) (node (node (lf 10805829787) (lf 882787997316579350) (lf 10805829787) (lf 10805829787)) (lf 6376005711) (lf 3244331) (lf 1026930672914726964)) (node (node (lf 10994520702000933650442) (lf 8781505953182282924068) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1826911) (lf 3457383) (lf 1035937872303784008))) (node (node (node (lf 1138699) (lf 855775192826560520) (lf 1138699) (lf 1138699)) (node (lf 104466155389082) (lf 8781650089261079969866) (lf 104466155389082) (lf 104466155389082)) (lf 15973613744) (lf 13422911560)) (node (node (lf 10182981044251920580612) (lf 7453250294686092181516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 56630151028807) (lf 3162371) (lf 1035953265466703896)) (node (node (lf 105563922088080) (lf 7674755346455666966554) (lf 105563922088080) (lf 105563922088080)) (lf 16040714439) (lf 3522871) (lf 8412580088802280210486)) (node (node (lf 7449485359) (lf 891813892429758502) (lf 7449485359) (lf 7449485359)) (lf 1859747) (lf 3391869) (lf 1035953265466703948)))) (node (node (node (node (lf 548875) (lf 666609712007053320) (lf 548875) (lf 548875)) (node (lf 35737416605713) (lf 909818391173873702) (lf 35737416605713) (lf 35737416605713)) (lf 1108016365720846534) (lf 9328558124)) (node (node (lf 1187979) (lf 999903577189629960) (lf 1187979) (lf 1187979)) (lf 140200551866543) (lf 991349) (lf 15435874315)) (node (node (lf 10404368998033136959498) (lf 828753600833699860) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 57729796874309) (lf 3260687) (lf 1026930672914726956)) (node (node (lf 125355399856260) (lf 7453376406470775062560) (lf 125355399856260) (lf 125355399856260)) (lf 14564352199) (lf 3162443) (lf 9150485882748046737466))) (node (node (node (lf 1335443) (lf 909809593067159560) (lf 1335443) (lf 1335443)) (node (lf 1387172460461588500) (lf 999910180299456586) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 16040681643) (lf 425991)) (node (node (lf 1140957193) (lf 114356189265928) (lf 1140957193) (lf 1140957193)) (lf 106115624206496) (lf 17114783927) (lf 426008)) (node (node (lf 87971266199692) (lf 7453178242589612261398) (lf 87971266199692) (lf 87971266199692)) (lf 12175202411205714526218) (lf 3326235) (lf 16643981356)) (node (node (lf 7046832167) (lf 6494019616045590200356) (lf 7046832167) (lf 7046832167)) (lf 1108007568218308758) (lf 3162463) (lf 126456722931776))) (node (node (node (lf 13221666949) (lf 765702099425329160) (lf 13221666949) (lf 13221666949)) (node (lf 9076626847213796245654) (lf 7969930297422576746566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1958119) (lf 12483387450)) (node (node (lf 1543675923) (lf 7969660049559096819724) (lf 1543675923) (lf 1543675923)) (lf 55531042054213) (lf 1007725) (lf 125351037075480)) (node (node (lf 10671579287) (lf 8191264178321450680342) (lf 10671579287) (lf 10671579287)) (lf 7449731147) (lf 3391789) (lf 688180)) (node (node (lf 26941055131661) (lf 891802893152731172) (lf 26941055131661) (lf 26941055131661)) (lf 12913288357382577569822) (lf 3482023) (lf 1035937872303833160))) (node (node (node (lf 614411) (lf 936839987327189000) (lf 614411) (lf 614411)) (lf 69823350956091) (lf 974931) (lf 125351037075467)) (node (node (lf 10256524826167014998022) (lf 6124994653782087483412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12027736546106405347334) (lf 3514795) (lf 105557411659820)) (node (node (lf 11208532131) (lf 8781559990880253329434) (lf 11208532131) (lf 11208532131)) (lf 12396576851988690042896) (lf 3211583) (lf 12214435894)) (node (node (lf 4228243495) (lf 999900283486847014) (lf 4228243495) (lf 4228243495)) (lf 107598678058756990325784612) (lf 3506557) (lf 125351037190228)))) (node (node (node (node (lf 1106053) (lf 909804095508938760) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 909820590197129258) (lf 1466419) (lf 1466419)) (lf 9076870067985174806694) (lf 6040158219)) (node (node (lf 1695889) (lf 972885277557686280) (lf 1695889) (lf 1695889)) (lf 7084410014100092207262) (lf 8523817079) (lf 1117018061242564708)) (node (node (lf 12550627475) (lf 909828289731313684) (lf 12550627475) (lf 12550627475)) (lf 57730333810761) (lf 3195157) (lf 125351037075500)) (node (node (lf 3691372583) (lf 8191264183819008819232) (lf 3691372583) (lf 3691372583)) (lf 14967054487) (lf 3178833) (lf 125356808634426))) (node (node (node (lf 872488965) (lf 738675003700232200) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 7674755366246876266558) (lf 101717107957927) (lf 101717107957927)) (lf 15973564586) (lf 126452897726516)) (node (node (lf 3288473609) (lf 5682263784414951669772) (lf 3288473609) (lf 3288473609)) (lf 5033746499) (lf 2039929) (lf 100061598367768)) (node (node (lf 4228128799) (lf 6493992586751244533782) (lf 4228128799) (lf 4228128799)) (lf 42336231399437) (lf 3277089) (lf 12214255668)) (node (node (lf 7046733833) (lf 7305703376888051138596) (lf 7046733833) (lf 7046733833)) (lf 66526426865689) (lf 3342687) (lf 109957203198024))) (node (node (node (lf 319495) (lf 882795691481792520) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 8781650087062056714310) (lf 136352328261814) (lf 136352328261814)) (lf 17114718439) (lf 12885426187)) (node (node (lf 10403111059) (lf 6051225687487578062860) (lf 10403111059) (lf 10403111059)) (lf 125907571876035) (lf 14093884496544902529118) (lf 125351037141016)) (node (node (lf 14966579351) (lf 7453205266386399789082) (lf 14966579351) (lf 14966579351)) (lf 14027448523) (lf 3375413) (lf 15435874356)) (node (node (lf 11068532859376786292772) (lf 936838889426518052) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1859683) (lf 3375481) (lf 136352864600136))) (node (node (node (lf 1663115) (lf 855777391849848840) (lf 1663115) (lf 1663115)) (lf 96114251527134608588390430) (lf 1007667) (lf 1106004)) (node (node (lf 819742003734659206) (lf 6051252713483388846100) (lf 819742003734659206) (lf 819742003734659206)) (lf 8486430125394151096454) (lf 3211529) (lf 6040223788)) (node (node (lf 11476983971) (lf 7453223284083444187168) (lf 11476983971) (lf 11476983971)) (lf 14027399313) (lf 3350935) (lf 125356540198966)) (node (node (lf 11879702695) (lf 7453340380972290916390) (lf 11879702695) (lf 11879702695)) (lf 15369781444) (lf 3408255) (lf 17046683732)))) (node (node (node (node (lf 1597573) (lf 855765297221763080) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 891809490222497840) (lf 12550856883) (lf 12550856883)) (lf 8121032807) (lf 1138732)) (node (node (lf 1302663) (lf 972886377069330440) (lf 1302663) (lf 1302663)) (lf 1581121) (lf 8523800631) (lf 1144040758518464614)) (node (node (lf 1319067) (lf 7453376399873705295892) (lf 1319067) (lf 1319067)) (lf 114912455614661) (lf 3277079) (lf 688172)) (node (node (lf 1035923583015338118) (lf 6494001601647080685604) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14967005383) (lf 3391829) (lf 8486529196882861523002))) (node (node (node (lf 1409392645) (lf 909811792090447880) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 7674737355146901635140) (lf 135802102669479) (lf 135802102669479)) (lf 7315497005) (lf 900819990092513334)) (node (node (lf 5436219409) (lf 6272559594774731063308) (lf 5436219409) (lf 5436219409)) (lf 15235326147) (lf 1693419988130267224) (lf 1026926274868150296)) (node (node (lf 6375596059) (lf 747680008495218710) (lf 6375596059) (lf 6375596059)) (lf 12249124496039062568972) (lf 3408169) (lf 105558753935412)) (node (node (lf 1400875) (lf 909828290805055524) (lf 1400875) (lf 1400875)) (lf 16644776136) (lf 3457381) (lf 1117002666804346952))) (node (node (node (lf 1630343) (lf 90166933094408) (lf 1630343) (lf 1630343)) (node (lf 11585104751532957909034) (lf 8191327257303536304202) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114718415) (lf 109960223162440)) (node (node (lf 7748434236364146507923) (lf 738667311682322444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1026930679425286276) (lf 140204243271902) (lf 125351037190168)) (node (node (lf 10625612834976808763408) (lf 7453232287984164061210) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 13893198023) (lf 3506485) (lf 1117018059967332404)) (node (node (lf 1433647) (lf 7453277330577507614758) (lf 1433647) (lf 1433647)) (lf 15369789635) (lf 3539321) (lf 125351037141068))) (node (node (node (lf 79174300680324) (lf 891809487940616200) (lf 79174300680324) (lf 79174300680324)) (lf 106115691405471) (lf 111830139851395718072385586) (lf 136348770959444)) (node (node (lf 18143619768329) (lf 7453205263087864905748) (lf 18143619768329) (lf 18143619768329)) (lf 57729259987013) (lf 3178765) (lf 100060658843692)) (node (node (lf 1351717) (lf 828753601639006240) (lf 1351717) (lf 1351717)) (lf 1728659) (lf 3547567) (lf 9371981917422762115126)) (node (node (lf 12819226795) (lf 882796793409601574) (lf 12819226795) (lf 12819226795)) (lf 61029942616103) (lf 102263909990424) (lf 17046683738))))))
set_option maxRecDepth 524288 in
private def p17180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ba2e7c345161517360348b0c8b9701340c445c989922a1a181c31906050196029806487df12441f743f189220fc2086c06b021901f6034807c838b01b40e2410f80d6043a089c06b02250bb602c82ec85d70164175407980d201e2197c06f065d0ba602c82e885e3016417842ef80b20bba0cdc057033503ce02a80f281db0154076432d80de0cb203dc06900f508b624a822c84571254115422f892a08ba1c5c49307150e262498388870f124c1c34229892a08a20e3c06d038d12ee24784ba89af132426b425f899a097a1e2c4cb078912fe24784be870b124c1c244d9899213621f9c49107e50fae24883ea87db12441f645c58bb617122b2c5db0ac916f62ed85bc8b7317a42f345938bd2164a2a7c5e90a9d163e2f08afc802b178400a457f8bc2163a2bec57f0af915ae2bf856a8ac315fc2b045558afe15522d1c5b90b4516562dc85948b8f173c2e345bf8b9e16fa273c5f509cd15de2bb85cc8b6f15dc2db459d8aee16722dac5b50b9516ce2e485b28b4f17242d345378b9214da2c0c5e30b0113462f884d08bd717bc26845e78bce13422e9c5ed09a117462f584d088ff174c23f44e78ba211fa00ac4e700292ce612e813d03d609d2557c0d300aa2aba571c05d15c52b5624a8ad4952301d4548489f80ea227a198c077066101fe038807e833b01740ce41a580ba06920d0c05d0341067e02e819e834701740d141cd80ea073253cc07514f10bde02f82f681ef016c07b4b37894a130a59ac1490a7b016c29e4b3387ca00d22a9c55d0b9e154a598c86d0372283a594c3bd15052bfe036813d04ba2ca4086452980da14dc29985c90bc615242948afe89d301ac09e825d01a6015c0f7816d046613a20afc0bb02bd2bae09e805704662baa595c06b16552cbe55b80f3079214842b98278965b049c48844e9838e13a42a34b2b82262ca629681c695cf07bc1ea8341161d14b6573852c8ae716d42b94b2793d208cc4a045278bc2149a592c07302a61752591c18514ed2c860a480aa8a1f00cc171408d811a143c2e485b3079515162a281c6963f143c046452b80ae14aa581c0cb06b202aa2eac0cb0a3b0d6c055450d80a60234029850d0baa147458180ec82bf0a840af4b1d80da2ada58dc58309e92c665568584822301ac0884b17820e05822c8c5e30b21161e03a81f50155142604685090a1a17842ea84f50b0e019400482e8962b165c1b94b1380ba07dc0554b1186220dba587c13d00d6034c1198ab6961b00dc03e4511811a14442da85cb08952c261a18053056e2c22585c05316130c1c1754b0780a60c1c17745138a260232582c4d504f103be02980ff01dd2c0e118819c960313e42cd4aff838e00440864afd8a12023257dc30706e52be6029803d062a0192078c05301fe03c257bc4d504ed15c62e485708a57034c09d806d04ba08cc0868aeb157614aa2a5c5b50a952bd606a8aa88b1b15dc2c64af382e20622285c50b01192aae12e808d1556043253fc08d06e629fc2844af183f6118a55ac16f15692bbe02980af00f20194576c4f90a052bae06980ec838709740e14a9d80ba2a7256ec48f15b92ba613782a295cf17242a445078b3a15dc28345058a9616d42824ae581860852571c1f703392b8625d8adf89a217642f485e68a83173c2a04a9d83ee2a7256ec497097516ae2f485aa95b72aec2a34ad98a2202322cfc5e90b3d2b5e24a821b04552b5610d822895a7106453b4ad186ba02aa567c36907a92aa602d8155047603da2a2c08d155215122a1c5e10a852b360b68403033514e62ea8538959714d427cc5d509f12b2602a80ee958f03fc0af4ab780aa2ada2b4c5f50ad11406064816689e7178c28044db89e6136a562c5e30a8913b62c6808d09da144a561c50d01192b062ea8586957f0adc1784abd80ee0d5c0554ab99572023255dc5d50a392ae62878a8b01d92ade046850d09d313a428e80f28a33178428c4aa580aa2a92550c08d154213d255ac20300ba08e40ce4ab38b9214b2558c31f05bd2abe09d80ec955b178c29445838bc2160a555c5291553178c2854aa78a620582552c0d31547023428684e90a3a03ba29ec0d501ed147e28f85c90a75145e28c85e109e913ae2f18516832713ac29e418b831600740c9411980e6035c08c4aa18bc2142254fc05d04062a760b7819c8be700cc0c445e589b213ce2f984f30bca13422b3c45709c113c62788566953705e40bd848c8ab317a42ac4a99950a00d2543c49f09b5158e2fa85628ab71344543855a897b123c25e45a18bb61682292c4a309c113be2778524952f176c2ad4a95855e2a4e109821101552a460ff81cc951f127c1388234913f05c40e643ad85820eb2184c309115a0c1444f4309860622bc184889c898f129c263456d8bc215b2181c3170606228a000c009000a00041a2830305d203bc546c5891517172428f409d813a028c01a4a8989a216f4543c5db0bd52a160b9817509192a0e25384c295030da405545af8bc216ba53fc5e10b2d0eb603b835f06610ea61d68483075129ee03b82bb14f529f61ac805f063e0ae417b4a7b86ae0cc22d4c4d10546179c2f4857887870f0c26885a90bea179253cc177039929de24784bb07da29d62ec85bb8bd216ea539c4cb087e29c60eb84d10aa6173c2f64a6f8bea17ca536c48f093612f225cc48f0971) (ReplayFast.packedGroup 6 0x150a2a2c1c503d205b444080c70a9a20fc2a2816703d205b402b806d0262052c0a4814d111a20bc453825d0b67034c11985f516551536063816d107e2c842a1454585562234173c25d16062c9a0e2c08512be21b402981c5130602d4081810701fe27a44888a0b12762bd41cb89f7141a0b9c1a8839b14010b9e4c181330112004407341c590da021444082e7015e23940e28b2c85cf27a44368881010a071448882ad018e0b9c294c14b02cd0b9e09388e513ee0b9c4d2804d0b9600bc07442e783d601020e2c0c701f627a449d82ad137d039e03681eb1555022603681eb04ba1512042c089010a21ec05a80af130e04ac473408581ce02141738089010a02bc07381c5036223a20e2c12d0112021405a80e7110207140d8899903f20aac57241c5810a039c0d8892b01a228f40b685f082c70d6417b4085907e02240568881010a058c40b80b11642211a0b1c951110d021604489cb010a205c0588846810b272c2a680e70112021404080831102211c0b6888d04ba071c2a485b30ae2151c29c8529038a03540b1819b16720a7c45483ff115607ec5724163846203dc0ab88a702c609c41e649cb9102039c0448887010602b415681c5137f05240b3454d81ce05b42a1c88d159a20820e2c16d111a20bc12e8aeb15b6071a044c08901ce0714295c1b1142d0db62a981d6838b21ec044c0e7110214ac0e282e703f20db409980891312031c155821481130db4099813f011204c40fc81e902da0a9c2a18b6d132e08ec5b9829b04b6134c26e81c713362d342a64543854e150a4b6c9d106ca272a4a8c2a712d90db60f4816d00ae26fc0d88a3116ce024c4a888e9170600dc1b68b0e92a30a9c0fc806d15b22b0c2a58abb038e096c5b9829704622abc4a8436d96ce032c4748b8314ba0db45ad4b83818e26625c0c3470b1d26fe06181f903522b941538049137d25b60fc8ae4838b14ac0e280e705cf06c44b641c58a56039c44082e7018e07145bec1b114792bb601b8311067225de03285ff95da01ea0e2c50503d205b412e81c70a922acc29b81a916d203442ff81c502c225da173c52b01ce06c4173813d14792cd618c806513a713f42ce837285cf14ac07381b1147a039c29581a9036207a40b6825d038e1524559853705ce2cd44e981c5809a071259acb6901a217fe0b088fe85cf039c02b81e900da05b412e81c7158a142c1a0854715762bac2a48571156614e427c88810a5606c45be8b7f00b6052459a823104f2066c5b4811104ce110c00283c90bfe019405582e703f629341d28a6696ff06c44a84b7d96d203444954b79959a23c25bbc15701ed14ae07388810a562ddc41f445f88be137a5bbc1e902da2ddc04980c70196211c452813316f22dee417888715ea2dcc410825b01a214b25bcc13303f207a40b6806d00ae034c296825b16f20a5c14c8231155e2a2c58f8b4586922d125bcc2a7110d2dde5b38886967f2cfc4c94b7587ba0fda5b9c15503f20a9c11d829696e3114421b4b6f854e08525b6c133027624c2590c2ab16c914ae07381e9110214ac0638b21107d14ae295883e96d70ab44b0452b81ce07a44408b2103d205b40368057111a097409e8acd0a56071c410882f0a8e15245628b350a7215c4285823103362c9c13c8443115607ec10a4b218a0a2234423825d0a520582507ca2302da17c406889169413016c5904505827a04cc4c540e79102257c4368a0f11ca2dac4c18133015e00dc07380cb14121414587c065161e13ea073c88101ce2d9415389e896d7220407389fd8556150e0638b648a2b07b456140e790da283c47280af13b6257c4fb81eb04ba04f429480e702c2260a073c86d13b627dc0f58a0f11ca02bc02089a5006e257c2a184f500ca13fc03d80e71222141450482f9027a014c0358881018e14540548341042a2c7c2b88b268a2b031c1bc40e78a8614540688acd01ce05a4165818900a227f2593c29f055a2ce41188b35164d283e43688810186283c4d28049809201fa507c1b7141d150e12e81eb0a4e150c5b48011038d2da612e813d02192d9e1538b6583f2085213fc27f01552d8e0fc81590ba92a060ac8a8096c30f8c21c4b5f85660ba25aec45301552d6e0b0807b09e614ca5acc2bd05c12a061038a8096af0f7421c4a6394c60d5452f404183a201025aac33900f52cc627a89df8a322cba440cb311102277a5a9c033031d2d461148559169f15e41514b4b86b20de2598cb4b16612d362bb8448969706b40d788a896930e0c0734aa78b1e2a9a5a3c3a5105d2d161a388ab09ba229a5a1c02503112d0612d82968a5b043429681c6967f0d144c74a6194c210045244b3d946210045124b3b82aa14f2597c13b01a62b22588c03f00f107160c481750871001e03c800703892c3e29b8160818b031403f45058636283a020c04102d601e428281c4961b2aec56442bf89a215f415242bd857e0af42464a21827e163a2cac0c906f10cee19d85950bd514ee29d8a8b01e5220644081b114412c2e07f8aae9607071c57fcac50add092e25a824a95fb071c2a38aef957603ca566c0d10be12afe01b8078950f034c079450d80ba14322fac145165d136e26484da8be307ac57f41c380da070a2f7c0b9162117b61a383728bd307bc58745e780b22b322f1c34d157d17860348aee8bb7017c58140ef826a)) (q (ReplayFast.packedGroup 6 0x24a62288466924f177c25d491f83fa05dc0cf491995f2245e28b80ec922307dc47a48ff809601fa47ac16f033d23c606382ad042923a620182ee91cf01bc1a6858e91cb06e44f848ab818e22a60a580aa914f031c452c14d015522360fa889e910f29d425d43a980b60ea20e2c1c505d12206467810111690ea602f83a890f7032406088cc90b700dc19a807a865b0f041964847808a2d220ffc07503fe02aa41fca7b119520be06780d3116d208602a8aa2902f014401a45f586a60ff417542e586be0b922f8c261152117ae13681bf04c515ee54b857a8bcf09ec10f82628b970f641f642e585820bda16dc2db003e0b922d9c2bb05b916b610c8561045116862d185ea8a97167c2dd83eb0a9311e41c2433f85a20cfa2a3c4b5075d151625a824c8a870f74219452d80d601bc1e2837d0b5a16841c343e1892e12f21efc3e107be00d2295c45b015514a61ee83f88a3b1144270450595be12f21e2c37d078909e612e827889d313cc2c2444d829a032428e444380aa178c54680f287930f8c21942e795b215cc13a41c7807a0c0417581c596360192088c3d5011312b42704085828208cc076400789e62b1400340418082276c295887a808302140208061011103660a48820811320fc0448041038a021444080d9108e02c4096881681b307a40b685428113221c02080ad11020ab441f89bf0082020405681c511020ab4417852901a607a40b6888d04ba08cc57e4041838a07a40b6805700da0214440804105ce02244ab8103020e03fc4b088f512d224bc57a839712c625ac09b80d912ce0e6c4b2835115b2064c2a585b5038e0444139846112de100c226411183d2179c230896e81b3258408188f501fe24bc57a8963026e041c4b4839712d607a402b806d115102261738041038a07a40b6805700da021444080d9022202241e4844301aa2bd40aa80f7145e26244538231073604e4512835115b2064c59e819a8887110c47243c991562db41e4844381fe2dfa1e4c159126214b40808995072617d44c74089910202140e2804105ce0f245be811101b2110c0ad8545020e14140b68057011213a41cd84610a8e0d541a88a4c8a8f292c1a98a6689d3118453144438a0a05b402b84e901aa03dc11884b50a8a041c221808914720e440d489c3150a172a221c443147228ec1cd835114651516282816d00ae262c4cb808906aa1522274c50502da015c2f8808909d203fc45244e984ba07a40b6805700da24c42d9899687930b9c2828881010a0714020811101b205b402b854502ae17c404484e907910f9e1f38b328a8b07a40b6854501aa03dc1cb8231074a216c0838a3904ba071c2a3853914c2066a42dc50502da015c4c5898f011217d61a9854988c2266a2a2c50502da015c2f880890a8a13a608380ff129a0e4c4a4835309d115160b681e904ba071c2a48571126208cc13c84d315cd044608881f90a8a024c0aa85f501fe2dbc4a045f583f22dbc4c44545822203640f4805700da17d42a28af5145e262451588a702720d1c1cd858f144a165c18385ec8a8b07a402b806d16da239407f894b0a8a216a472c1b1133117d608880d90bea22ae57a8397114f26240838a2c8beb04440fc81e902da015c0368b6d114e2b642a585b5038e096c29680ff12820a9c14c84d309ba11244a9452d82da07a4036805715b2152c0e3825b0b6a07e44c482a70532134c26e84491335044606c81e900ae01b428281110a5a055c2fa8a37147622a61a3885b8b1e165c03183728beb05b402b80891156041c2fa839b10b60d1c1a88a4690b7296c1a28a4a8beb29641a38a5e8a5b0364088850502da015c2f8815b011214b41e4c16d03d209740e385471576216c49841118a0a07a40b6805700da17d406a80f7046222a40888a37131628ec08383471472163c1cd859715f628ca088c1e902da015c12e8089038e1524559857104f206c408883c914c922a62828397074a22a4044898b020e28e2454cb3f020e29641a28a488beb14140f4816d00ae01b42f8825d011222a42a280d301fe08cc59585f5132d22a60b685f10a0a015c04488a7914e14b608380ff129a252c1a2852c914f264c49883450202263c1c989948be3262c07f89428a5b0e4c4a440d98a5a22a42f88aa916e6036413445f182da015c4538acd0a5a23fc0838927072e0e6c2f848ab93260d1c4cb48a9922e040c4c448a79232040c4c5452d8a5a24c408188f08a5b03ec07f88fe85cf22041738b6b0a5922964a7835509d311844a9444388c207a40b6805704ba04f404481c70a8e152429c8ab30ae2066c08882790792110c53342e7910202140e2804109d227f4173852c90b7034c11980f285cf07a40b682ad05ce288a410c2ab02cd14b6063852d042917c648c8929123e04f41a8808889d3031c5908a0f018e0ab45b282ad018e05b4274891901f626fc4a144e9855a031c27489bf16f115164a58347129d14b606380a502cd13a606980fb0be22462020c1c503d205b404288810a8a20fc4238543110e20fc29680cb00822d9c446404183d20104274882f0a9b0354074452d910e22942a6888d03f207a4099816d00da0a9c57a882f01a62d9c049852d04b60a5c14c8231168a2ada020c047009a205c020885a8a9b04cc0b6805701120d1c1a288a7113613a45a34543908e04cc41080f916f6) (ReplayFast.packedGroup 6 0x225c2db80a10c020be41df82f9004a20c41e3836b1226104c31b46019202225c17c83bf004a18041e389128c03104c300860d07ee182c167841b113119f61be83848c6f017449086370802208c43746378cfa038c31b4921904622ba48ec44f0c7d22b609a88ac9093112c1538848912f16dc44b80fb0c09225e2db889701fa1812456c0bb1041225e05082f91202225c17d88231159246e09a8815819e2b22320c13902c1078e0a18ac88143078c02f864105f2078c40a8823014122560a180ec8143028444a48a191420c4418a8a50914328fc18d8a4081430284478481583c6205402f805d130206c44c8489580be017444a8a03035a287244ac1e300be017418d8895035a281a44ac05f143d21fe0d489cc902b078c2db81030c09078e02f805b105a16dc44281e3108a04d406780f915922aec29a82f910462274323c0bd02c109de01f80b100f5078e02f805b105a033c17c80a30122078c1bc889c83c7191c14f805f00b620b4154888b0282017443582ad10fe078c11980f30a4215cc13b84d3017e225455b85e900d220f408e8814912b017c051809f068e0f54450484989a60a6a2dbc883120216dc02f88311126227418788a29063206444c82fb115d104e02f805d0962104a415c05b10560bec4184819860a20622dbc895062a16dc02f884912450ebe25883ae912b017c48085b700ba27ec0d889010b6e017c52045b78b6e0c34180890100b6247444a80ff128d2256094898c8b6f24041808307061a290c02f805d13fe06b450d84610c7e225452243cb8b6e0f2a489c05f00b6121c24083ae921b1584117490185f2009c00b82dc91df0c2c183830d14d122ce30783f2912b100c306489191220c6418d8a529123293c18e8a5091070be4411c0a301220de240cc2ff112919ae1ed83f88cd3220c439465f8ab208ba323c09f0122059a320c05d13ce06c4513463f89620f8c20b441589561052316c13b154918a62ac8228804b208c012836b08d202840488214804b009430244e989ea160c17443bd89d201ea012ca8309820ef401244c18952094c26240259506208c012847f0c5a0c1c18282fb1132130401380170c52254417046298c5a0c1402e830710e60dac01180170c5218fc0cc80e9129a190231fc05b106a01744398647046611a415388908c5b017c02e806310d6228c0d5895910b1009631f866900ba016c0118017094e197c31680e901c60094477466980ba016c0118017094e131432f862d01d2038c0128915103a06e407f890d055a2062012c62d002e00940cc866b12a219a40c78185103606c4485488f84322d420e3c2b3038d18a631481990c6d217630782288c87190c0cc868c9047217441988228a7714ec0cd48498046005c07448338146027c1ea4823894e131430284a700be016c1d7848700ba104c44789130046005c0748823127a03ec07f89009047016c41988231091223e489809f0122017c011801702ce0aa412980e912362284459888f12a9246e02f893d01f6246c4968921046625562008646927b016c0d88954904703e4411488f80b620cc119888e9227017402d8023002e21c449e80fb01d2244a4b3c967142628141fe8a1492cf259c52a83ff14ad259e200840314d5259615189638afa17ea441c1a71105105602f805d08ae10524a6c0e3104921764b1885d129a258242ec017004a062442e49638142024410a896090a306bc428496188a211924afc94315ad256600b8b4290bb01744ac895f134e06c442e495f80ba06ac0db886e92b301744578a110352275a4abc4a30989254e0d681a91365254602f805d129f0f6c209494d88c2149425182a70989252e27d8589060e0ba40048064926b10bc218840e85fb0acc17e82e8813b027417b492f85760cc247ec4af09c123ee54d819c82270f0408948f9828a07cc58248eb82762a1a46bc1e903351a2e0a080f28d0b01740cf802b015519fe2ec85bb07d519d622b84ab09bd19c623d822c88df11bc238894a8cdb052c0ff438188f20e041f8464587b60fda2d9c3f907ee01442d942d785ae0b6401a4635887a060c10681dc8c5701dc03a8b608c4f21944f2830113cd187e1ed861985ea104a304c4a509890f5e1eb864e8acf12ac2b343d782020f5c304807700ea2d5c338867f0c4e00b400c802b0d2e0b8c0c682d1030626f2304c10108ff129c26243d78cf2191410e849b091e133430483b70cda1a141be807700ea2d5c21c868b07ae0b4423f85a30709185611585610bbe12f2307c5bf0ab9180e10c822a8bfb107c212869489df17642ac8ad4821306040c18634820324bc04d8077003201d4015819d12820ab41548645020218ac0c4860f0212060c5ab8634821301d4084410192820aa4080410991ae042412e89a310aa06b44da4109936224d4119899c820325040ae8029003200ac0748189020219d4301861901c6060447689050466241a080c64f043217f42af84ef0b46182433c861f01c60df40c08109070e040447645fd95ae08a430a80e3030217f230ac1810c29207e1be8386903323e440c88eb046606b447e82a711f50426084881f046620724a5c387129308ac4a1c5610b4925060388029003201cc074812e91af01c403a807311ae25640e7895a927701dc03a8b70924f1584493493189e2177a497c029013203da495c5a10709))) (q (q (ReplayFast.packedGroup 6 0x6040c1875e8ddb1bb439c81810e011bb60c281830dd9205601d80648d23068c0cf823f15351a361b0892e8d1300dc032461b87ea186a33bc17703fa0672331c1b71039162e2c584468c8708140d146298c5211b442e46298c5212ea287c0510a1e06421b8c34306e1186e02881908c0b0d84198441187c61042233c46708a610ca2eec0510069159654d81a0821f00e406880b5021e293c0324547828620521fbc35105f90fae1a582b705d10ea6189833712ed05f60e6817d08650e1609c88e886f7050c079423587ba10d2051c21d0469017e54483ea80b725ac2b28a8e804f03ec07c884a802f009c34880171652198a013c91d0d1a1264512896900b616ec48e868d0146009c30d886f0d120cc4228854280b716ec48e868d00b61a24437861a80b72474512868d093212ec2ee85410b3e017c02e805b07ba0fdc1fc82c902fe19dc41983a90c0a0ec449f83850c860dec2a34605923a289402f805b075218141d8838507160dec07d85470c8606ea48ec05f00ba2472516c40b145923be1a288ee82230d6c0884279827a09e248dc0f91235294e0588b10930f12544c34a5181fa2c324cec05515710716188803d00c903be07f88ef060e2a2c0778013000a0712295c06b0c591166248899c882f1164295428783f6229a142c287050a02aa127c435112e105a07ac0f5049d120e241848501bd093624484810499293e55684f6949b029c1ea4a4b8c8a19ac1ed80511495254e0c0895294972bcc524c44f086909a6039807504d1291e13789fe806b01dc01a45b387ba16cc5184a3f83ea07ec21a40a78126029a518c3dd07f228fc51848b195e6171e1ee8a3e8087010c4584173891205cc2e34a45829e035c07b42c787ba14a41638a4195e628fe02883f6806b0aec01a4a3d8f120ecc3c94a3b83321fca51cc00b0b1d0b1e1ee84350872114c1638330858b0b141984a378406067a519c26f0549254e4ff857b15a921f643e885312a6268250cc18115a90e561c6839515090c2625a830884ff09fc50c4a3187ba10e457983f8945f088451740c580960312515c39d0722123243eca2b10f928be1118034945b08140cf46c78d8e1f0a502ca050fe928ae0d981a710c928664448a19035a27c243ec9dd12a621f2284c0590a11289e02780e88acb15942fc427f84fe27740d8887c944b107c34644ef89de2b7213fc1af0372219213ec27d04fd28562588410939b061c4e64963851a159a270c2710545077650a81dc88b7258c26c428f851e116c270485d90ba0fb2511c54f0af1287e283836e943b115c33a846516c6118a2bfc57f09fd286e16882cf0f7118fe17a863e92df08644b746fd830a1bf250bc20d03ad28562aa85c292930b4433e891307e517ce07189488b8f0fdc0288188814f029c1bc4505891e141216bc2d707ed0b762f982dc880b17742e3840494230f6c508461989621862509c205033911be1db846e94230bd43054a0f822a047c54a4a0d803a00cc16e4a05940a1b8a505c3b30d8f0edc3634a05876a1f5a500c219093608d24ffc20d05451dfe24b849b09321dfa480c48f120127ee132826700ea08924fbc07300ea099a112c225044e00d24edc165055d25964b284d893af060411449d18302264a495c4cb1255273656e862994ee176423d862890bb11c442e45ad892a16b24e5c2710b5126fe10685a8937b1fc4437871e9363087c135488f84e2223a4cec43d0b71162e2da858a9337067420b438781c60e1a495c37d1255152e168854a88df038c2374999890a1224207494992920e2a4cbc3d909322b4a4cacaf108d124ae249892a8947128c26f44a18942124420c8ae0931b12644c64993843208a2486c90d09a1264606582148b5b16b426845c1843e09ec13244bd8b82170c2b085a3132208b2237c46f0979264623e838888cf0d5c1b18466931f06142e5438187020e124c6c419097511d62af85610b46134423a8388931710ec050498995120fb24c3c48f09221d7a4c1c031003e03a24c0c219045925be071822a92d7127c13884d89227168c2e042c7858e0aec1fb44bd897a17642ac859f122524b6264892c92d3176425d495987b625422d0c5a1071125560d3840492a31294207494d806a089c184c37f09190c0e18483029297152c2ec494786fe037a4a2c425164524f600f818e925b16e42ec8adc9247176425c49218716250c1174913870e11f411545058992125c282490195be12fa073c13d01cd028620c80a091df02e44a548e9816a2c5a088c1530221110e0a1844284f307ac13c40d9818e036240cc30d1031044e09f811291af0d4c47448b181662d52455c1f9115520ae0598aec838707ac0e145ed817a17b22f1c0590bc5178601b85e082f305e441545c984e217222e6c0af0b99225e0fe8a7891230da410080aa910705bc0ce4283850623f2437c41d030610f42e5483183ee068a284c5090006003c0e2482b846e0682411c58f0cff003c17442ed85660bb231bc36902b213741ea460d82da235a184c60d06110c0e30688af060622c2306c8ef112106360b8818c853b09a414e460b8962103a300c16f034916de0fb819e88272b0417443eb88760faa050c49907b219fc25d40178826028417c80a30122009c00b837905ba016c4158301060e2512209c0a108260c04183830d1202220c52144139202) (ReplayFast.packedGroup 6 0x29428641ed901e07b40f981e7117e231446086390a7518f6118819c8c732a74145888c8a7706dc45d453983ca07cc46088d501960d74589432f836e22ec461823d1539066e1a182b5065d00460a08055046600345618ab70a7200440cd400d8016003429d416d83be07dc0fc88bd118a05b4119819b0a3e23aa28bc1b711a5116e06588cd068a0d1c22d88c881e3145c078463781fe03dc45a462b85de0c344694625868e29fa311c80f0bfb06e446945fb80da07ac56145e9918608f445e42bd857a205a2d8c8c3047a22d22d2c40111a5149646081b511a5146e15688c28a17232c21788be89db02fc1b944dd860e203a26bc23d118513161a982ee894f08e446141af835e234a24fc00711a5116e1d288d0887327fc2bd89d6877328143638a0b07721b52208c6a907af10fc36743d5887a10ec38d43cf88761a8a1ccc399071e12321d1c39f07462a6a1d4ca6d0ef90e5605a8ac6871b00e4187c34703210c0e1818925066e2332181c3390666232a16fc03302f60fe417142a9856617d214ec44f08c50a6602882e284d70ccc1b84215807a0ea20e1c4d50f81064605c8b34831f14dc3204179894a05ce227841082d7004c1744109821227044f881a91111042608481b10356214a084c9a1036e219204ec8310cee2172010c025013a0082080c173031503a6074897103622102074c1b70356210a04ec35b14990106334809d0322010204ec669036a06dc0d58862813710fc0ed402d947e1154232402180422a0a015c43b0e1100860158b75076200b4231844f088211a41048995078e0094253838d072e131431b869100421f1c3e587c5093a135c2fb85bb10de1c2a010c02114361f4a010c09b0fb2008426b402b88c6265423482c9076200b4227844104120f1c01284a7159e18dc0ab802b00421f6426b809b0f8500863ec849d093e1f1c3e7876d0cfa1304128821f0b4a1e84010878c813717dc2cf867d0f9900b604e8303013600b4028852905b5026e04e809b103203a45218301115d03a618382fb113102761c983a30985026e04d8463132a11a418188a31142113c451802b140e00b402881a9139d00b601682da8137005c2318453132a11a400388a7089e0094181809b113a21141878893017a0f5431b815702a6222c416883d0056034c435809d04660d0c475889b0a3610bc5568b6910f102761ea863702ae054c445882d0bd220f204dc31b1142118c4ca8469089e00ac501809b137621fa04dc52900a200b601681890a5100b61ca852880572444294802b034a007401982e0805712a4262819f02f200745ac40259276114429284a3078e0092003c9e1000d00862be8ae8800f01d442e8006803309a42448438800f17f40848007005a00a400c802b00422ca404e4021811e006404c802102ce01c4039812f005203a2010c02d0042006403984c10c1204040b589fa800f001c084826b031e023c04d8215036e06e4029807700e2019c00c8075005601cc0c481c3136626e44ad89b711b626bc0cf823d04720d2c15b830d015e0fec49b89b505d604ec0f584ec84d711fc0c782548387026c0478019005608540c48190831f13041eb80990136130403a807313ee0a0414e8485031d06460d881b9036e267a084c07513c2042434b418f898a05ae1548940800f27840034109883a217434e400780ea01cc003810902d60a344d8416b8212001c3158859032228941fe840109a608c404d8071003201d4015807312ae067c0c7884d10c220e4408887502d60744135886704f22bfc0e1426b89a608ec26e882905be21c20c8c09b003201d401580730d2a1a7432984c10cb6067c0c78639030a2b5441b884f109a156412e81af169d0426003862b0136026408481910d3a1a7c32984c10532196c137809b003200ac0cf818f10ce06ac42a41918212001c31588590802107404d809900561a5c34d865109820a6432c826f033e219a084c0070c56216404d8019005606441358401083a188c084819f109909ae00c802b00ea06442f3809b011e1a5431c8625030e067c10a804190a22132003c62b10b224ec2d88401079e1a7c324849f013600ac0d28059013201dc038806700ea01cc2208439008212241a5829d146609ac32d865304e225ac22d8813107621dc2fd8133016207a42be850b13fe001a2d8c09b0056069404c807500e6218441c843909120a744338a3304d60974325863d04e219521e7c07700ea10da16fc073107204ec03b886d056e0d2c016801907820f3c2d88ac105d20be417f82df10d128ce4fb83d68bc7178c58c811290b318ac42c4a25883a1a5a42cc09b003200ac0cf886b0356063c42c44e3884a138a4f0c07500ee2d5a22dc26f08b628ca193c3a5064d249e24d8927132527363aa81830df126ee0288b5305c126ae0c281810e5525de23d822892d3162c177493f95be2632314c43d0c5124c605983eb066a0ef222fc0b903890f461e8845e923b0ecc3f8443980ea01dc21c46e1876e1b82292c45108c61494232485f8c8620c42324629830e18a2271c1850c51117622e8282850f0da414343d3895a0f4c27140a384e6126c20f80a312622b721e4c36906c20f22051c199014519a648e866910bd247648e81ad035226ea48ec9ab03662782474c497087a2732292c4a316c6149242ec3e3149120ce22783c88ebf)) (q (ReplayFast.packedGroup 6 0x232406681e9116a045c1bd85230b1a2aec00688bd0286034c45b80db00aa021c0178ab70bf6003c45f82f103fa0fec2a281a482a7021446480cd03d222d408b837b0a46163455d800d117a050c02a808702da2adc2fd815282db034c45b80dd014a23040fb869107f6037a08bc00d117a08c40f48085078e034c45b80dd005e0ebc0d0400d83d222d4006823304b22312006c1af11820214464811711aa100c0b681e9116a050c04380cd01be003455b4259835e230404288c9022e2354201816d078e018411888c3054e096414d416d83d222d406681f503f222fc462823307460dea08bc1af118207a445a814301a622dc04380cd00c207ec1bf81b9156e05b41188233117223141558117052d05b60d788c103f60dfc0f488b50286021c066882101fe203a069c0d302da23540f488b500d602144648087004600a403081fb06fe0d7405580c70196203c45c88cd01fe0d14316435d82da23540f488b5027601ac04288c900aa021c1a0836306ba144c46588cd0b1a0adc26e82e881a7230406982f7835e22f20b6c0d3117a0f2c17b80851192034c45e840303d222d40fa816d117d0bde04288c901a622f420181e9116a0334011802900c210b417b80ad05d6029406f80ab119a2304119835b06ae231446188d111960a9c5a085e285ef034c45e83cb03d222d406988bd05ee230c11988c5010a23241a9813b010e01ac02a8ad90b6a10b4201806110910bde04282f7119110b604288c906a6034c45e840303d222d409d806b010e03341188ab701bf021446481e9116a0334011802900c202b417580ab119a0d6c1ab88d10886232a069c02f01a6037c05285b71181037e08580d3085a00bc29780de885b021446481e9005e0d4c46a8205085a0692069c0d311a50bde1a980df83d222d4035813b019a021c55b40d38216021446481e9004600a403080df040a0bdc1a0834501a602aa17bc1e9010a042c06f820506fe22d409d806b00aa021c58f8a8b0bfa23aa06fc4831332103c24380de810b0bec4078085046200bc57180f0832707a445a8023005201845b180cb118a2c4c11988bc81db03fc45c408583d222d404380cd010a0d041b2835f06b2234446588cd028601bc1758ab6810b203c13c88bd01e200bc030808503ee1892042c1e9116a015404380cd006203b40fd81f703f207d446a88bd118a22fc0a0806d15de2b0c17588cd05ee0c8c46983ff0c1a064c290880f1102021217bc2f707f61a2c1d1c51f0c1903b60f488b5010e0334011802900c202ac2ed80ad018e233440788b901fe04d4076899d1516000c27d83a28c4b0d3c46a840b033d17f6017863c8b9f021c066802f156e14be11881a0885b088c4a341e983d2188c46081f705f510360d688bc83d307a417d44078362203a1e5c1af11810e9e31188c086ff008c0148061015a0bac055835d119907a626b81e88613101c206848c81a7233406580d2844b00bc0cf4087810e089404f822303e607ac46a88bf085a0c22112c08703be07a6017819c8227110c45a4087917a07a445f81ef118a173c13080310052008c00d822503e22354017842d010e23441bf894d074e037a043c8bd03d222fc0f888d5085e232c0f788c50b9e098445b825b0116021c06683c102260f2c29745cf917a07bc46281e9117e00bc54844a389be12042194259894609622b8c80f0632188c46088d305d615c440a88bb0362244445e4571868e0bac4e9453b827218921a7c34906a60d3c46688c9119601dc2ed40f18bfa2302004c14101fe0024078851785d60e8e1d180648013050402a82eb00060024002803b01da22ec2918abb122216341fd85cf1192102c46a834903e62b0a286c1fb15a1142e05a810700c9112e0c9860c87470c6c46942fb917a09e613c880e85d702e440742c1917a09e60d888d2837301b4037850a82970bec5af4061901e234c03080b7836222f2052c0b7101d027e25388c480c3203c03088b5014a230c0ad823d1105018605281b90462203c04f806101fe018c46a88b902b6051c0a6816f11ea20bc4688a2d07f623241bd8351029506e6052819d02de056c407409f91a6203c05281b7037222ec46188c1110608f411c88b5013e05ee47888b882b7145c45d414b8a461634177406191a6052c45c814911020184461414b820e230c4678061888202940d888bd00c222d411e819d034605ec1cd860a80c303fc45c805500c2052c46281f3029a234426a8355028e22dc0358131014a2c7c28985710aee112c1fd81a3123e08c413c88be82a7003c45f82f107f6247a04fc80f016a231409880a5013e235406981b71176220c48882c104620fec464830d02b623440a988b7105e2c2c48c85231516231c2c684fb00ca00242e782eb119a0d2c41f40d381a6203a0f6c1b9101d027e407809f01a706e4460409f901e02d406988b702a623441aa81ed118a04c4052809f0132014c0db88bb118605bc441815b122208c411f82371192101c24680dd057a231c57c8919147213d2160c0a5081623d20adc0b502620c341a8850901de07cc0f288cd11aa03ae23088c081a707b440780d311920d4c28681b702de22ea069c15d01d6042c0ad83a301a607b4407850d06920d3c46688cb0a760b0409880a5013e001c407888304622464463805114fa00d4517840706111436069806b0262) (ReplayFast.packedGroup 6 0x13454c41dd839e2afa0e2c1f315ed070e17f82a88373051426a85108347080c0d141b385722ac20d7c94b097d06962528959129e19ac10288828343123c496419f89620eaa0cec24b01ed065e24884930f89064e4bf893901fe21920bdc48f15c1021e044843504da021a0b6c4950ba613442df856102d905de21e81870b7615640b6c97707d903be1a280ee82c704d40b0410f8206043a0adc4890446088416b4153850a0f4c20b4141809e260c170411787ba29041fc411388a20a0a079c357066103c618980ed870a2b2c28540eb869a0cb206fc43f08761ca2042c185010a08ba06ec1dd07d9036e2dd85590ce20fb2069c5c70a5102de24a85a8814b1d4437b886f0ea5027e419885d075a24d2048c45516b9022e2398a76810f06fc12f40858c1e0fba030c6e10fe5017603b8361114901562a98228809327443a7403b8ab62742007c347028a163a006c2071151002e0618048801302f45c0400385f6003c45c800301160154047880f00c2002c46281e50a72230446680090019003e02a80c7074d000e00182fb00aa203c01d88bb00ba003c464880f068e0d2446888d508160292007c34506a60d4446688d5001e234201dc16f00aa0254407819f01e2015404a806101960d3c46688d5068a102c4644003800609e445e800b894e203c54f815a8007203c160800b1182000c462800d901e2a7445d803b00aa021445a80c7117203fc06588cd028202b40298677117e17ec27c85168017000c40781b3035a002c45d816f1179002e02a8095101e06b40ce88bc8007231402a8091101e003413c88bd010e01b403788bf119605dc00188c70bba22ec005805d919a032c0d988c08017003403688bf02ee01bc46580550122177445d805d0a49000e043800b000608c404288b502820154056880f0c46230406580c7119a22e418880ff122e0192043c085116a050402a80ad101e014c2c78531010e01740784087810a22d40a08055101e233443d80cb11722304150839480bb015440780c700b9021602a80ad101e014c0068061074e032c06388cd117202142c180b7010e18dc083809f1186233c45e823b07362314464813703de0c1c41140b780aa116c1d3408785f6135c1d38055101e034c45e8087096202da069c055074e031c45c80d311920e944688139019623341a3839b119e203c18c8085015a014c06d80df05ea1dac33280dc81bf1de434780dd832e163a06dc055074e032c46680d311920e6c46783a511a20fec2b840d3810a160c02a83a7019623344078307068a169417740b7810a160c02a83a70196233404a880f010e0fec47d83a11192116c583408580aa0e9c4078279117a021c2588085119e0e4454d8ae304f217a2042c055101e0e9c13c88bd010e12c427a80c71172032c46680ad0122023c0068319020e02140e288bb118e2a740b782430579015646981ed11820154469405d801222e202ac05507f6036a02ac80f00aa017405b4055800e203c006806101a606c40db80db117a22ec4618b1303ee2a740b7823f156a0d0411b8055057a231c18a80dd1192071c04f817a81bb231c46288d506ca0d7c1ac82f311a2139418181c281a7001c03081fb0156034c06dc80f036206dc45e89111175034e030800700222334407836311960d9c4648b090b1a13f41b488d106360bac0fd8407117a1024069832f00ca22d446188f101d9034e407800d000a00f401d88c711762a740b782bd0462090c08940a580c20d9407881f7010e1a1204fc0ff0b61021e41880c71172032c4668009918608c411e8239116a002446240858076142c45c81b3018e2302040c2e502c60b0c2194055816a22e405288c105d62334030851b0a0100c618685f4804704e4473401181961432007c80f0022003c0754011893e01841d381fb0ba9003e02e840c801b00c404288c9001a0d041a583311195003606988b703d222d404380cd004600a4030800d11a2004404088d503720da4055800f119a21ec59288b91182203c07f88ac801f020446a8055117a003446880230052003c45c82870795003e008800d11a2003c04288c903d222d4077880e8103004400688d10046034c45b808111822c944668055117a021c04288c9080613742c588d68103015417b401180aa22f404288c903d222d40438081013e23542018011118a07e41e540818152015445e800d11a2021446481e9116a033404082eb014a2334460819303f607d407988d5117e1484201844a813f015445e81e9116a021c06682070402231445f814104662c7202ac80f01b60fec0f488b500aa027c0fb88c1014a021c0fe88bf00da080c462814115862b04042862b1191036e04f81f7118202940f488b5040623140a081fd117e01b42e7409f81b6021446481e9116a0334017880f060e08941fd82ef0b122a2c0ce82310d16027a06dc00d11a2003c0f488b5004600a4466844d117204d440780ff010a23240f488b5010e0334410850900de0c044658a7b118d003e011802900c202b417580ab06b62332006c02f001a22f408b82030c7a003445e8117040607a445a8143010a232406988b701ba036c04380cd005e0dec291858d01be2adc036806f001e22fc46582f107f6069421882470919037e01780de822f003445e802f022e054c05288c103ee037e06f83fb033d054e4628153010a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d21f3c4c9099620021f2c18503061bda111c183030a1a8207ac22301e9017e248805e851712bc28e828b04090f5621e818707410e7e1cf87f6809b0134019893c844f291407b822704c90f461f483cf831601821e5c43d07a10f0e51a840313f10e26248843d030e29c21c2c2d107110dfe3f2843f0e550bde36786d705961b22172c38505ed0b5622782d4837307cc0dc41f7817a14ea0e2c1f704a10186172806082f7061449340618a520dfc030817b0786138a0bdc0610eb5022e04583cb02f501861bf806102b6071447481a10a5210ec1d3846f0d4507160e2815b15ba17642648458838b056c24b86f30dea07141db86a086ff14a440480610a521cac0ad852903420e9c21f874d08de1b3a030c06105030f8c14040db86fe170a052c70101461c12030c529014a0a5403083e10bb21564212841f0e621d744e8877a814b1dfc29480a507ca221c1f382c107e6172c3ab880b15ba176447480db07061c8a052c529079e0f543bf84b90bb216ec48084cb08e602944a2880087ab0f3c0d041a3834621f21e7c77f097217642ac8529074e0f3c1d1846f0ea90f3e21e83d508760cbc37943a388220e8c1e743e78eee12ec2ec85590eaa274439543e58976176416083c90ab21ddc4c9875480fb02cc03e43df88a208d21ebc181124d0f5621d843d0dfd02a611a8543039a02a449743d383ae288c4ff43d183060e8202fc2d100bd0f3621a843707ca0cc207fc0ff11d90f0e1ea83c2879711b41d043c9887610f438a43c38fd610fc39a43af8992132c401423381be1f8a013c233004e209217bc6c505ee1b221d5c3ff07fa27d21d3c3a7087610f438843a78e4210fc3ef43a3887a0f5a1d0c49113110e7e1db86e4846708cc08180ff11e5009e01388348503113c140885c860f0c1c4324395872a0ffc2008a28872b279c1fe89f2860f279c18389ea83a3268447181d113b106f629f81bc871f11e41c4436981720192197c18513250b7e0c281830ddd0a4e149875a842b02bc10a42b989620da205fc0bf0571077605781dc811711ac0454167868e0b7a00ec16f003903be05a80ee819303240b3401980320cba045c4cf0115002609c800885bf04e41e6401d803a0b7a1c2c2cf059a1b2a1bbc377142628421bfc56113a10df637486b904e21afa148c29107a506e61aa81b886ef12c430f43758aae158c54743678936086407183b70c290b662ac89d085271cec137874082b70dd41498367000e056c25a83dd16ea123416c8a3115e60b141b1843486eb14a414941f783ee1a421b3c5b305250a3614684af0a39006e00d807e852b109414a429386ce109414942eb85d6276a14ac41f10190a4e20f880480c3107c030417d82fa10da0b9c4b310ba225c0b9428b852a0a4c1ba837701550a26144828b01550d9e1b3837b889e0bd41f1860a86d3121c1cf840e86cf10a421287d285572b542bd8ae8813f12c404f42818cee2852102c45108c500ae01587d282a70a044fb82050426054a102c28113ee276c0a9c20502a5097e3e1802504bd005e00b82aa809b005c026415b802e056a02ec01700b90d7e00b8a948123005c0484153802e054a1aec01715790d3e00b85dc8023005c008400d802e003219dc01707bd0a1e00b8286806b005c01a427d802e09f2197c017141d0cb600b866c862b005c2c34309802e229a0ffc01703fd0c0e00b88aa8603005c22642ff802e2a0217dc01716490bae00b8a928157005c055425f8fae1f4c12f86670f72286c21d898b05f6022425082ea85f71dac4b187d485ef0b44361402b887a00aa0e2c1c512450bce307886e85d707e43ea42e184da254a12fc025032e097c3da87b70f060b84127c45709560f8c41983ad049d0b8604487bf0f760df43de82e10ed21974228896105d6118a170c49907b2087417042d587c620cc1e483ad05aa0cc2172c017127608140a9821312c10b56019899a84bf1f343e9843b05ca065c04482f30f9213442b582f70f8e19d4419856710ba0f1c195826d037e0b5423e825e85ef022449f42f38fa60b44228843b032e0224231836b05e20cac19d42f1802e114423189611276128c2198b6309021472175c017095e23f45b184de85cb1e2c3c7878505a210ec3c38785147a24aa170c4e70bae2632044c4c9099602243e842d7891a005c1f34089802e132c2288661011213343c442d589960f0a161c943130103a6074897b109606a44c2405f88760f6402f428587b21012100c201045611dc23e85a0811312b4147808908c6119426f82910ba9054e0a9828501110b064d589cc80fb0d0c19a836f0a0e01f215ec383008a0b5215cc34906e50aae03a8890855301ac51042a18f7a1f8416787e6853713242d6429783061bf2141c06d03c22b0a06ec43d041a060c06e427984f21fa421f873284f310f421d871884b30d8c497424b8932107c25d42478a32246a121c1bf10b908fe29a8abb165d08ee4af881e8467240c013893283d707bc0f589d8838b10ec2a54145828a0712087c133021d03c601e80f082cf05340b341f983f2159a0d6c1ad11c907b619181ec83370ccc0cd414b868a052a0bac1750c350896057868881fb03f42a34205895a0f4208cc14f0231080e0678a508403124c23a41fd887625220fcc415143907b61ac859483d30c7c5a541e585ca0e3c1848a14809b) (ReplayFast.packedGroup 6 0x25fc0a4804b04fe03dc01480470166279c02c803712fe0524522895d01ee033401780d913c6039c4ec81f5044e0732025c27f006e25fc4fe88e30096279403d890f007e03d401b897f02920674110807d011f0e6c4f6810510c901f64f889e7060a24c44f4834f021101ee02589e501ea289a03ac0d5144d01860598a1f00f5012e025831110c9012e4718339006e25fc14f804b13fa0182025c03712fe011c19c80b3009501864f1807300ea27dc4ae89d904ba1932026c39b13cd011e1a4834713e60a1c4f7403790ca0574083819313da0e6c047815d020e27b41288103121e064c04b803702aa02644f7813901aa02d4513862713ca0fcc4f380d507220e7403e88e3008e0b5a01bc09702ba041c4f68251011e040c487819301aa072c25a8391145600dc4718071008e0cec0268108806f25741f989e713de04e405a803701aa01ac0298009144e03044f28b5f00c21614560809513d1025e0ae810713da09441f989ef0272040c4878193016a048447189e701aa00dc04b89e9144e03044f283eb066e0ef204bc069029e03540298009144e03044f28b5f0b0a2b0404ac4f31586010c0ef835d13d5023e0ae810713da0944081890f0326035404788e3012e090410f80c10736279c1f980950232257204ac9ef027202d4085809481830354513839b0c4d025e04788e302ba041c4f6825113de04e4081890f0326035405a8b3b148a0e6c4f383f304d20256049807d92ba278c01b806913de014c0308b5f00fa27a2047c15d0206243c023854d032501f656085fb158627640f981e08097287c02140098012238c061829e801300240478097012a03044328037009627b400482eb040227ac28584f709e6031c4f2807d066a02fa063c865009627b401b82eb0a1613dc2798201008627aa056c3a5127101f6056807a8097023c04b8009012a012c4f3807d018325fc184829e80fb2194100807d13d502fe34689e880fb0e5c077893880970e4c004c20113d627bc17581ad13ce002447180bf12fe031c43289dd006e012c4f48261041601f2025c865018e2774025820113d60d1c17580ad01820dbc2cc84f304ee1732060c20113d6025c19c80c0817f219410089eb068e0bac0568097017e166c1b78335067227a4060c92f13c902fe0ae82eb040227ac56084f9044a064c081890f01aa052c049ca2713c9012e4f9804b13ba031c4bf805905d608044f580930bda166c2cb80bf0b5e11140b340bf85d62b04262409392fe01a410089eb05d607da025c06900b208044f5834705d602b404b80930412079c05f85990b2e13cc2c7800f055221f40a189e312ba21941308939006e27a406b807b067203dc4f28249058a2a141a74009835a279c4f7800913d2219410089eb13de030402589e481830ccc2cc85910335012e4f482b7018225fc09c80c313ba016410089eb068e0bac056804b13b2104c141404b8096030c43e8a310319078621789f2801308044f5834705d602b41b980c112fe016410089eb068e0bac2cd85971582078433f800883c3030c0f041ad835a27ba0f0c9dd03ce078413a89f2835b0b9c10089eb068e0bac1a0859b09f206b44ee80c3018e238c4bf8865006e0894285831a86830bac10089eb015a0dbc19a88e3018613b44ee431b83260e6c4f6426190ca00dc02989dd00d208044f5834705d602b404a833500fa0dbc0e7859710fa2764154800f113e257413089e2862f0c5c4f842eb840227ac4f8831b10c90b9e1d689e8855f279c18289f0853f27740d6c1ad10c90a1643289e704f70c344f84279863a27c213bc1cf04eb10bc4ec4269944e189a128c397032508c609c813513de0e5c49c420190ca032c0f7c1ad13b9072e4bf88650326040c29e890e8353242c41281a912290726249820082cb08b425e855f07e205162d1838e824b12542e8411f8992272a088c0e3124103ae01c819080c30ad419b80eb0afe01ea02bc499050a263200cc06d0a29000e2f3800308620ff40c58113039206fc10f82690b8209ec26081150032119c1048061075e1d643978389100d00661af81650155000e10f82690b8209ec08a800308a60bac04840038bce072c10f883307da09ec2e083fd0316044c0df84c104b60a7c11884330902094403081250246006408f83cd04f20d041578003135a27544e388e112fa015c0f7806f05cd000e1048341075e261c14f8003028a268c46e89731386015c0f880b10222271409c88e709fe29c45294145853e07cc13b8275028a04dc4bc81118222118a13bc1f3068215bc2ba857309e615dc224844709aa0ffc4d288d9135225c413b8111066a269a1ffc1f30682015c20183ff12da01bc2008979074a25d2200c13715b202c446f4003920e2424482800311ee07cc037805705cf04dc05882e687fb045c2f343cd879a1d7c0c286fa879b1d7c399420f86aa079c09c820f154d0f260df8a72870f08340c0888e86ff15642cf822b08fa0e1a18ac5eb14e109360678894838b120424481c504990bc653d8b7485bf0b7c3a181810e0d0b76458818a85230f241bf420581a60b72019c2f1040a0d5c4b080cb08a203cc1e6803303ea0c5414881cc84fb09f41324351892a2432199c343066617ba0b5c5190b060d440b581e287a708341e943f980a6016444243f393ce0d444f743ed923e28dc13140f5896a)) (q (ReplayFast.packedGroup 6 0x29ec4f2838305660bf417683bb057a0d4c20c8056802327b44f48001121e219401c800b00220c3c4f5403190ca27b44f58001121e002c1c64011878e27b4000890f10ca00e4005800906ae0de417c806509ea160c28c80fd127200440f489e707e627c403e82ef026205541ca850913c610bc0f5401193da27941fb8042800b219401b8001121e00fc0058005044a178421f84f509ee15b42c185190a4e13ac02c89dd002225740ba850f08c2000448780d1001208d444681f504b610cc1ae8131021900464ee8051000e004423089f3046a06cc4f3803105620a62008c9dd00a205fc000890f001606fc0c6888d02e217c40fa83f504b6278c17d89ef006a03940eb8551152e264c12688f9127200444f940358002243c06680cf006a24e42198011829e004202cc051039e2bcc4ec4043875a279a009c393002627ba01bc03713da27ac000890f007e010c4f4833506860c5c0304043875a00dc000890f007e27ac4f3834513da002c0c88864806f27ac000890f007e002c432882b13ca00dc0028335001a27a201bc9eb10ca02cc18383ad072627a44f7885b0a062aec009c001121e002c1cd8074801f002447f400d857601dc005800900d2003c17c8321064a279c43283f913d627c405c8225068a13d42c182e905de004c1ca803706c624e41cb89ef008625fc0068a08801f0eb400789eb06ae012c2ca897e801f219405982af13ce0d14000890f007e0aec00588ef00ca2acc27a858305d2004c01b8939072e27bc021897f001e257409f810d04b6283416d82590151003e15d89e7055e02cc0058001121e00fc032834509ea160c1748013006e24e40a7839713de016403480770012024c1b180ab001b00340ef800f13c5024e4f3834500160004487803f0166019427a858305de0e544f84037801623bc54581e30c0a27ba00ac001121e2574432803900a60344035800b13ca0eb44f386270566178411289f109ea13dc2c18527002a13cc0188169006e27cc086842b04b6070401681cd13b100de004813f027a27bc4f18361065a0c0c01b407b923624e2025c8650126279c05a809509ea13ec2c185370016002404b89e513e2070c4f98461046201ec4ee835d02be012a04bc00b0576181432089ee812b02d4000890f0072279c005827b00c9024e000890f0016219401c80b5012614d427c806514f6189a049c865016a2574099800b02c101ee00581fb040e27740af89e280eb151c49c405d8016055c0a6893902c625fa027c45f16020cca01ec03d0a15012e0a889e2808702bc0058225017a13ec0c789ee806f27640ee89dc800b089405785fe800327c40008037025a238c00289e5018e0be400583ad13ce0acc43282250bc213d42c185f513e6118402589dc806f00144f28865007a27a406382f9001600dc4718225015e0cdc2ff4037806e27b44f48001018e0c8c4f3834b13e2219400289e50016049c4bf80b5038e01ec1ca4037806e00141d880c70652010c471886513ca049c4bf80f1074a27ba021c00510ca27944f4800b042900de49c89e9006e010c4f640378002031c17c800b0646219401b89e6808724e44f48865000a279401e80c705f2002c10a88e3024e04844bf895d1662142a002c001018e0be4005804f063e21944f38075127200144f4803780520fac47185891516048401b400585760bc41714001800a27bc02189e513d600240498075127200041a4834313e627a422a805c8003024c04a89e7000204ec04b4095800a27bc0a689eb001600241b289f110ca001c05c80ab03be0262000c0e713da27ac06382f90016000404a84f506d2219204ac5830a320ba40098ac8812721944f5897f000a27bc02189e5018e0be400580bd11c604844ae81330c8e14d455d8093012902f605e800b044a13dc279885b017d024e432800513de27ac005812112ba04cc3238537074a23bc4f34005800a24e406a8043012500164f580e713da031c17c800b02862194061851901822b244bf800501d9030e17c80c28183002c06040c381720d1c58a404381ce27b402189ef018625fc0788864818703644f54043818e039c164804312fe0c9c49c89eb00162194061845e8183146406040438592039c0638043064e24e2021c13513d6002c323853309e6010c4718121047e2572073c9eb01ce219400580ef13ca117c27d853712fe02f441588e302422574099816081df25fc0778075127103be063832113ce03bc43240e793d6031c17c80d913ca0c844f588650172279c005812711c6089427a84f709e6216c4f48075127205ac34689ee81b32194005812701b1031e23f80c681b320ac47140c7877e031a064c21906ea180a063c9ed098e0ee2061c11b09ea277c4ae40c1965e025a04cc52b012f046c4ae4095965e24e2047c3eb13cd01f600389e7001202ac04881df13e60e541a98968806f2cbc4ae402f8a5624e2014c2b7069613a4112400b806e25fc432800b13da0414017400b806e25fc01489eb00fa07b44f989f1000e002c4718865015e014c034802913d600dc4bf839504fe27f44f181b913de0324108830080fb219401489eb08c207ba03dc46104fd012e0e781d313b20b744d0400b84fe002c0844029805200dc023c12b12fd00a601b897f005224e443280fb005f04a44874029806e25fc0a4804b0a7a243c04788e3006e) (ReplayFast.packedGroup 6 0xc43a28757033200bc3574035802e1d5c01887450eaa106c1ec86f9087a00743ac80250eb6132416083a0806300745948758802f00c422783e3053a005c2324031803a1d640188253050100c600e86090eb100be210806310e5008e08b83de803b00741638754803b007424786f90c5e18c40178755087a008c39b83d109361d04018875b099209c4001850509b6047c2f282bf076e083a018c0230962093c33a828f05a9008e01787550df20b04011843d08ba159c3a0826d04860f4a011c02f0582056c37c8755087a12dc3ad8add0bb2153c42e8023037e285c3a0402f8c6607e4322874b0b6614a402886f9087e0f743ad818902de18643ab841f034100763ab801d132e0fa416040238eb2056c22e875b0eaa068400ec43d0df1005e51f8990802b005c017879b00621e5c32283db002a008c1bb801d0c3100c601187630e7610940bd402f9652005200bc0230e7600543cc8b29002d008e00a802316521e6a011c15b002a193c381802303420a2c3ce4023887e1e4200ac5b30f121e5c39d80150f36108c3148702802b008c3cb84c10029008e39d87970f12008c35e8427030a018c017853f037606540bc402f8f2e1cec35e81850cbe00a6071800280471e243cb873b0f021e6420d86bd00c61c0c00fc185041a05dc0de4019859a10ec213818511660cba00bc79b083e1d8c1eb8702802b1d8c14087990e761c0c179832e802714a45ba8b29040900460c281fc801f12744b24009852e1cd40c08760800b088c00240038e3e001c3d480030fe200241e887f480131d3c00187f1087a003c3fb84c9000e1ea4260800d0ee1000e3a780031652004400387a900061f0c21080090fe5004600180070f52002400387a9000613043b889d10aba15040c08a3b165206ec3e180630da900262608b3707b619ac0d281010731000e00787f7000e1ea43fa800902b62b742ec85590e9e286400187928013292c3fa87710fe60024125400f800e1ea40a9811308a21e4c3b8821d001e0f743a78a190aae15a4043400f800e1ea408987710cf207e43f9874f01b626f2004c5d90ab20122003c0070022002400787708023132c3f6400f8e9e003624a803a8013001c0048793051a1fdc264874f03021254106821f00170c544df4009801208343a78181055600943fb40098fea1d3c0ad825b02e61fcc24c84bb0bb2156450c4007887e1f72002c6a903021ac2000c005000227ba002c01113ca003c063831f002600c2000c00512fe000400889e5001e031c18f89eb001a27a419a88e30016219405c811d12ba27c40038343001205341b280ab074a077c01740018016219406382f90002243c01c800f0022279418f89eb0172019427e859d001a0dc44f44011818e0be4432800512fe002c00a84f700210056000890f002627b41c1800b10ca00344f482b5018e00e417c800512fe160427582d3066e238c08e8035108d004e06382f910ca003c00689e900160c8c19089eb13ca02e422f84fd0b3a09aa008c2250025003e4f3886504f600344f489e7000a25fc005802900250016002803711c6004400789e4802300144f5800d13d2002c0278864800b0004487800b002224e448d8abb0a6a00140418162800b001400889390002243c067800d13d20d3409c806f001600544104011802221944f8831d061a01344f64011802225740398017029e219400689e9000a0004487800b0012014c01c80b500ca13d42c1802303be02ac1ac808e802f0004487800b1272219401c80b500ca091c27a4011800a00344f48001121e0f040878864800b00344f48001121e27bc00889ed000a0d2c4f3801710ca00e428584f50a320e9403d4017802e27b2002c01113da001400bc27910c9001600c89f3000a278c09b801113da27bc00689e900de0004487800910ca00e405a850b007a13ec0f5853700ba005a00cc00513c604dc00889ed001a27a40378001121e07cc00c88e3007e02c400f8865007b014c01e401f8002243c00c88e3016200144f181f3026e00444f689ef001a27a4037886500a60c2c56189e7040602b200cc01913ca00444f6804310ca0c6400f4043800a278c0f98137002227b400689e900de0004487886500a600e405a803d9542142a00fc0c513d5006600289e303e604dc00889ed001a27a4037886500a60c4c05a8aa10079001600889ed13de00344f48001121e00240ac801f06b607fc4ec800513ca01141c182b510ca014c18980b5007a13dc27c858105a60cdc471807105fe27cc00c8133026a257449c811901ae0a245bb403581a22572002c865002227b413c80b50002243c01c89ef02b2002400f835b03fe00444f6850b09ee13cc06288e300f2074400289f0803f00444f68001121e002c4f580eb10c900464f7801107260a12008c01113dd005605a886480230e4c4f3800d13d20004487839707d6005449c400d8022003200aca8d1235004600a897f00220eb40254015802a004e09588e2801b27ac00689e50016004c27a845f10c9004e00689e50022160c28c814b0026279a00ac00d00ee00dc1ab801f0c4e00544f8814700f9007e01b81ed00210036008800f001a238a008c01f13de00d4471832b10ca004405a8046803f0d8401a88e3001201fc00f8330806b219400589ed075a279c185822509f6169c27b858109ea160c000890f006e))) (q (q (ReplayFast.packedGroup 6 0x107435589d10d7500b601c803f0abe168c016403f800200e401782530d66005c4e886a2805b000400980450d961b3c2ae85bf1652000454183b1005a00c40294039800e000401c80170026011c54183b1099600fc07182c3103d00fe0008013002e0e9c00687108073000401782530edd00d650d8034806f000400b8a83076200a411d80028023000400b8a8307620042017c47f000100a6014801680472ca4000401d8352012c011400986da08b2000c2c7000600040048017087a001c265818706a2038c00e4019805e00641c5402d805a0bda015c063005500c6213802a805f0ed4015402d87d20b92005c00b00261e8a013c0e9004e00b408180f9104e06ac414402d809206dc07f4023903606c448240018002201a00ec0010dc5002e00087a680131cbc000c2c7004600cc005801d00021d8414a8008800300b416380010016007401780310f3e1d7410d827308720f3c3d94031805e00b41638001003a092c05185d905b21cf2017c2c700460004005801d0e721d94376877b083e13ba016c2c7004600cc000800b003a1cd4052873080470b1c016400180660b1c011800b096e00041e7818b04ae00bc48f887c805f00041e784b70046095c0c5800b005e122c242856510f900be0d1826280030f3c011809d0016007425b825700b20002011c2910045002e0178a4b003a0dec005402f949600b6148802c803b007421d8056803b0074016c0330045009624381c480330b2c015400b879e00ac48e80170066006400580250005002e00585df0afa175c2b185d90ab21ae41be86bf132628040d384e0804b00cc005805d0bb10066019877d0dd20d9c3fd400b87c20ea2004c77d0012249a003c00b007200ac0288019000e004c01287ef00e21d44165821900c1009601c80510016004c16d802b059a062c1f284271391006600c80070d6d00660288013001600e401586af00321b7a005c7db00a2004c3f180390e922a0c1d8802b007e1b32003c05109821eb4003805100da001c02880370ea61bdc02880650ffe13240274007800e002c02f802d0ee5001e393802500be132421e8187000e038c1a8402580a20094353802f00160e1c35b402f8d4e1b3421f84c9030e0834155888f002a1adc10f802f00621b4a016c2710d02000c36e896f01c6155c2ac80c914de15e44b585c905460a940f8813906aa02ec016400b80161ca4009805080732ca4028400b80a2004c0c0820d00e61ffc1f382ab00de087c01c8181041a1254005407380a212a4146851d05c201ba02fc0330ffd01463fe82c700be1c9c028875108de1b7a038c0130ee901be0098794807f061401f406d80261d4201cc23301be10f4389402b805600dc036402b8faa01bc01580390de20224027403980da004c044802b083a00e4386406f802601b63eb85b30e1a0144015406b887e00c2034c3ab078500de1f1883310ba113c59b860902f2254414e8677046e0c8c0f24023804617640ad848f0b72068426587fe8047008c0ad84bf15ba0e7a011c15b097e0ec401b84990046000c1d9825f00d22014028872c80d3115c2b3867505ea18fc15c8245033d00b6016808c80870b440c2843b008611ec23e83f112260e12033c43d02d901962698025804a1ffa030c3b50be5017e38e80510fdd0176071837e80b320140cc877680ab10744c7403189261342017c183087a08342be8555148e0a8c0eb85eb002900b6033802d00b2176402f803709321a3c0fc802f0c3a00b402c85d900be00dc23880310a5219cc0bf805d00aa18ea017c61d005a01642ec802f00be00dc236803102b601a403080dd0d31018601680590bb2017c01b849900c21a3a02fc0590bb2017a02cc05900ca14a4308817f0a9e00bc034806d041a0752032c66f0a9e00bc03486350c2101662c9854f005a123c037806900da0164032806b0a52188421f81d9067a16e4104836b099224a434c406b80de01ac2d583c50a9e05fc02e861680cb153c33d852902fe184c02ec06900da026a02cc5930a9e01a4036843b00b20174309406180ce07e2017c02f005a092c04f868e80bf00b412582810d1d00be32b82c7005d01760c181da80b301bc034843b067d00be2ec85ab005a0f44035806f0d0e0f1433d402d8d261a0c54183b1002e000c30380e30a59007602887150006007450d805108761c34211802e803b00cc02b802d06f60072016c43b00a2262c16887250832068200ec05900ae00cc405843b07a21de400e80170992123c05b84d109e200b202cc03307a21ec41e88059092e015c21d837b0f560f641e889450e7d016602b843b07a20b44050837b0f5d015e028871480a715241f74051887a0144212808a80a3061c00b404f87b210741e5404d8d721ba435484c90019012e0d58662809320740d5881a808f06140c08716808b1abc0c286ce8087061421d82d102c9006e522853d01ee006c097403f859e044201ec0e3039100ee23b805e80730f641ea403782b612ea01ac185045e02140a2855e805f0ecc0d7402b832e022401585d1152e1b2401787468063056c56e402f8e1e1f140718181045d00b610c829b034e2a3a00ec779101609c43d74017802e1d5c00e87590df200943ad849d006a14a4069802d0e820404579820d046a11044b2826d04c60a4a016c0350a5200743ac83dd005a005c26086010e6e) (ReplayFast.packedGroup 4 0x860018017004a00cc07180210d5a061420e886f0b861584114803b0da1008600b802501c60fa41d180550b7a0082012c017004610741ec8a1b010900862648124801700c401a4001801a0fec22084650002002c48f802f004a10d2000c023000211041fd803f08ca118c065896709aa0084034403f8102118a017c23d005d002e11c802e80130024005402180122d92000c021000100e600482de806f12a4000402d80121e92014c0090d7d009e00486c0803b00243d9401b80121d9a009c0090e0d00461d884c3000100360048255005d00260008009005e004c0c582530502118c006846510be007415382111306048c079843302fa1224132400d800200bc0048463002600340c5825301c2006c156809d004e0004109802f055a094c008401b80121192008c01b1652029a004c001005e004c006802d0022082415682a70426250401b809108a60454133827d037e085c00b8003005226ac148804300121caa01bc007001a00dc00a401188d2000401780130316094c23080410502190a006c001002600cc016802f04a6005c00886b50dae1b6c21d84c9001a1a92008c001002600cc01680110aba157c2df85a3000200bc129801715060ec400283a3009a010c1688380802300040098033005a00bc12980170746013414080070022)) (q (ReplayFast.packedGroup 3 0x38c0058005802e000437380e30056062c3988181045e206c2af81410b46215c00c82a08007008c00280031436027c0018001002e00b421d803d004d0016000809f00390006010800100660b1c4044001858e003400480170042000c000826f04da0014071800e800b005c0108495000a1aa400a820d043e001c13183c90d9d003e00b8003006e0044160822f0abe168c00940018002127400784d9041a17dc2fc86a90ab21714071822b045e11ec0da895480130b1c01080170072000c004801b0052038c117855f0b4600dc0088013903e001a004c0030002132401080170432066402d82c7002627442b0806b0011) (ReplayFast.packedGroup 1 0x460b1c04f8001000a1b640018001000a1fe400b80310056007c39140058066000400280070dd6088c26480310d56019c00b4007802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17180 : (runProg 6 (evenMask 217) (s17180,get4 s17180 0) p17180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h64 h68 h76 h78 h84 h86 h90 h107 h110 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s17180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5827 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1171 71),Z7612,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2623,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u7 Z304 7),(R Z6833 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1583,(R u121 Z2955 121),(R (R (R Z4621 u48 48) u109 109) u112 112)⟩,⟨⟨Z555,Z7079,Z555,Z555⟩,Z1822,Z3373,(R Z5216 u86 86)⟩,⟨⟨(R u20 Z875 20),Z7416,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2145,Z3633,(R (R Z5514 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z6742 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1276 121),(R Z7721 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u20 Z2676 20),(R Z4231 u86 86)⟩,⟨⟨(R u71 Z328 71),(R Z6866 u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1614,(R u57 Z3033 57),(R (R (R Z4768 u76 76) u86 86) u90 90)⟩,⟨⟨(R u78 Z683 78),Z7155,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1846,Z3428,(R (R Z5271 u86 86) u106 106)⟩,⟨⟨(R Z967 u84 84),(R Z7491 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u107 Z2230 107),Z3710,Z5593⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6779 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1379,(R Z7801 u116 116),Z1379,Z1379⟩,Z2825,(R Z4330 u106 106)⟩,⟨⟨(R u71 Z362 71),Z6890,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1698 65),Z3107,(R Z4833 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z7251 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1977,Z3512,(R (R (R Z5345 u48 48) u90 90) u112 112)⟩,⟨⟨Z1028,(R (R Z7529 u28 28) u116 116),Z1028,Z1028⟩,Z2310,Z3782,(R Z5662 u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6806 u68 68),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1487,(R Z7838 u116 116),Z1487,Z1487⟩,(R u120 Z2914 120),(R Z4484 u109 109)⟩,⟨⟨Z440,Z6958,Z440,Z440⟩,(R Z1762 u106 106),(R (R Z3259 u125 125) u128 128),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z7356 u28 28),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R u71 Z2018 71),Z3570,(R Z5407 u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z7586 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2542 121),Z3866,(R (R Z5712 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5842 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,Z7618,Z1182,Z1182⟩,Z2657,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1590,(R u121 Z2962 121),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨(R Z567 u28 28),Z7089,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1826,Z3382,(R (R Z5247 u86 86) u102 102)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z7447 u28 28),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,(R Z2161 u46 46),Z3647,(R (R Z5525 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6751 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7753 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u20 Z2686 20),(R Z4254 u90 90)⟩,⟨⟨(R u71 Z332 71),(R (R Z6872 u68 68) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1638,(R u121 Z3048 121),(R (R Z4778 u76 76) u86 86)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z7160,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,(R (R Z1868 u68 68) u116 116),Z3443,(R (R Z5286 u86 86) u109 109)⟩,⟨⟨(R u20 Z973 20),Z7498,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u107 Z2237 107),Z3733,(R (R (R Z5610 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6790 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1386,Z7819,Z1386,Z1386⟩,(R (R Z2849 u53 53) u56 56),Z4352⟩,⟨⟨(R u71 Z369 71),Z6894,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1712,(R u62 (R u57 Z3125 57) 62),(R Z4843 u76 76)⟩,⟨⟨(R u71 Z736 71),Z7272,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1987 7),Z3522,(R (R (R Z5365 u90 90) u102 102) u109 109)⟩,⟨⟨(R u117 Z1064 117),(R Z7544 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2415,Z3823,(R Z5670 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6810 u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7844 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4490⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z7025 u116 116),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z1787 u43 43),Z3322,(R Z4893 u76 76)⟩,⟨⟨Z811,Z7384,Z811,Z811⟩,(R u71 Z2023 71),Z3589,(R Z5443 u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z7591 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2560,Z3875,(R Z5741 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6718 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1217 120),(R Z7625 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2661 u116 116),(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u71 Z319 71),(R (R Z6854 u68 68) u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1595,(R u62 (R u57 Z2970 57) 62),(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R Z623 u14 14),Z7101,(R Z623 u14 14),(R Z623 u14 14)⟩,Z1831,Z3388,(R (R (R Z5258 u86 86) u102 102) u106 106)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z7472 u116 116),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u107 Z2219 107),Z3663,(R (R (R Z5535 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6759 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z7757 u28 28) u116 116),Z1341,Z1341⟩,(R u117 Z2764 117),(R (R (R Z4287 u48 48) u90 90) u112 112)⟩,⟨⟨(R u7 Z336 7),(R (R Z6879 u68 68) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1659,(R u121 (R u107 Z3058 107) 121),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z705,Z7196,Z705,Z705⟩,(R (R Z1919 u102 102) u109 109),Z3469,(R Z5298 u86 86)⟩,⟨⟨(R u20 Z980 20),Z7503,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2242,Z3753,(R (R Z5637 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6795 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R Z7825 u116 116),Z1393,Z1393⟩,(R u120 (R u117 Z2853 117) 120),Z4400⟩,⟨⟨(R u1 Z392 1),Z6898,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1729,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z4858 u76 76) u102 102)⟩,⟨⟨(R u71 Z745 71),(R Z7281 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1995 7),Z3530,(R (R Z5391 u90 90) u109 109)⟩,⟨⟨Z1082,Z7554,Z1082,Z1082⟩,(R u107 Z2444 107),Z3833,(R Z5686 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6815 u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1560,(R u57 Z2941 57),(R Z4548 u102 102)⟩,⟨⟨(R Z518 u43 43),Z7047,(R Z518 u43 43),(R Z518 u43 43)⟩,(R Z1791 u43 43),Z3339,(R (R Z5196 u86 86) u90 90)⟩,⟨⟨(R u65 Z843 65),Z7398,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2053 u56 56),Z3610,(R (R (R Z5466 u48 48) u106 106) u112 112)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2585,Z3879,(R (R (R Z5768 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6733 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R (R Z7695 u28 28) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2668,(R (R Z4224 u86 86) u109 109)⟩,⟨⟨(R u71 Z324 71),(R (R Z6861 u68 68) u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1603,(R u57 Z3020 57),Z4691⟩,⟨⟨(R Z651 u109 109),Z7139,(R Z651 u109 109),(R Z651 u109 109)⟩,Z1836,Z3422,(R (R Z5266 u86 86) u102 102)⟩,⟨⟨(R u20 Z926 20),(R Z7477 u116 116),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u107 Z2223 107),Z3690,(R (R Z5567 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6766 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,Z7783,Z1372,Z1372⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4296 u90 90)⟩,⟨⟨(R u7 Z341 7),Z6886,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u65 Z1689 65),(R Z3092 u64 64),(R Z4807 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z7217 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1937,Z3501,(R Z5321 u90 90)⟩,⟨⟨(R u20 Z989 20),Z7516,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2262,Z3763,(R (R (R Z5656 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6799 u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7833,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u120 Z2859 120),Z4448⟩,⟨⟨(R u65 Z427 65),Z6946,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1754,(R Z3233 u64 64),(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u71 Z751 71),Z7308,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2010 71),Z3564,(R (R (R Z5401 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1100 u30 30),(R Z7568 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u57 Z2509 57),Z3859,(R (R Z5692 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z6822 u68 68),(R Z268 u14 14),(R Z268 u14 14)⟩,Z1579,(R u57 Z2945 57),(R (R (R Z4564 u48 48) u106 106) u112 112)⟩,⟨⟨Z547,Z7069,Z547,Z547⟩,Z1818,Z3353,(R (R (R (R Z5201 u48 48) u86 86) u90 90) u112 112)⟩,⟨⟨(R u65 Z851 65),Z7408,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2078 u102 102) u112 112),Z3615,(R (R Z5489 u48 48) u112 112)⟩,⟨⟨(R u71 Z1163 71),(R Z7603 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3883,(R Z5774 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5837 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1172 71),Z7613,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2632,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u7 Z305 7),(R (R Z6837 u68 68) u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1586,(R u121 Z2956 121),(R (R (R Z4623 u48 48) u109 109) u112 112)⟩,⟨⟨Z557,(R Z7080 u116 116),Z557,Z557⟩,Z1823,Z3375,(R (R (R Z5228 u48 48) u86 86) u112 112)⟩,⟨⟨(R u20 Z877 20),Z7417,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2151,Z3642,(R Z5521 u102 102)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6745 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1277 121),(R Z7735 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2680,(R Z4232 u86 86)⟩,⟨⟨(R u71 Z329 71),(R (R Z6867 u68 68) u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3045 121),(R (R (R Z4773 u76 76) u86 86) u102 102)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z7156 u116 116),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,Z1849,Z3430,(R (R Z5272 u86 86) u106 106)⟩,⟨⟨(R Z968 u84 84),Z7492,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u107 Z2232 107),Z3713,(R Z5602 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6780 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1381,(R Z7810 u116 116),Z1381,Z1381⟩,Z2842,(R (R Z4342 u48 48) u112 112)⟩,⟨⟨(R u71 Z363 71),(R Z6891 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1701 65),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4838 u76 76) u102 102)⟩,⟨⟨(R u7 Z723 7),Z7259,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1981 7),Z3517,(R Z5346 u90 90)⟩,⟨⟨Z1044,Z7533,Z1044,Z1044⟩,(R Z2316 u46 46),Z3783,(R (R (R Z5665 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6807 u68 68),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7839,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨Z456,(R Z6961 u28 28),Z456,Z456⟩,(R (R Z1763 u102 102) u106 106),(R (R Z3260 u125 125) u128 128),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z7364,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,(R u71 Z2019 71),Z3572,(R (R Z5424 u48 48) u112 112)⟩,⟨⟨(R u7 Z1135 7),(R Z7588 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 (R u117 Z2544 117) 121),Z3868,(R (R Z5726 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5846 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1183 20),Z7619,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2658,(R Z4026 u76 76)⟩,⟨⟨(R u7 Z316 7),(R Z6849 u68 68),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1591,(R u121 Z2963 121),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨Z599,(R Z7093 u116 116),Z599,Z599⟩,Z1827,Z3384,(R (R Z5248 u86 86) u106 106)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z7455,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,(R Z2162 u46 46),Z3649,Z5526⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6756 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7754 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u117 Z2757 117),(R Z4260 u90 90)⟩,⟨⟨(R u71 Z333 71),(R Z6873 u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1640,(R u121 Z3055 121),(R (R Z4779 u76 76) u86 86)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z7161 u116 116),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,Z1871,Z3445,(R (R (R Z5292 u48 48) u86 86) u112 112)⟩,⟨⟨(R u20 Z974 20),(R Z7499 u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u107 Z2239 107),Z3735,(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6791 u68 68) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1389,Z7820,Z1389,Z1389⟩,(R Z2850 u56 56),Z4372⟩,⟨⟨(R u71 Z370 71),Z6895,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1723,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4849 u76 76) u102 102) u106 106)⟩,⟨⟨(R u71 Z739 71),Z7278,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1990 7),Z3524,(R (R (R (R Z5366 u48 48) u90 90) u102 102) u112 112)⟩,⟨⟨(R u117 Z1067 117),Z7546,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2423 u43 43) u48 48),Z3824,(R Z5671 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6811 u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1499 u125 125),(R Z7852 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2938 57),Z4494⟩,⟨⟨Z493,Z7038,Z493,Z493⟩,Z1788,Z3326,(R Z4897 u76 76)⟩,⟨⟨(R u1 Z817 1),Z7385,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,Z3596,(R (R Z5447 u48 48) u112 112)⟩,⟨⟨(R u7 Z1143 7),(R Z7592 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2581,Z3876,(R Z5742 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6722 u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1228 120),(R Z7630 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2663 u116 116),(R (R Z4215 u86 86) u106 106)⟩,⟨⟨(R u71 Z320 71),(R Z6856 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1597,(R u62 (R u57 Z2971 57) 62),(R (R Z4667 u48 48) u112 112)⟩,⟨⟨Z625,Z7104,Z625,Z625⟩,Z1833,Z3390,(R (R (R Z5260 u86 86) u102 102) u109 109)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z7474,(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,(R u107 Z2220 107),Z3672,(R (R (R Z5544 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6761 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,Z7776,Z1358,Z1358⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩,⟨⟨(R u7 Z338 7),(R (R Z6881 u68 68) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u1 Z1663 1),(R u121 Z3059 121),(R (R Z4802 u76 76) u102 102)⟩,⟨⟨(R u7 Z707 7),(R Z7200 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1925,Z3470,(R Z5301 u86 86)⟩,⟨⟨(R u20 Z982 20),(R Z7512 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2256,Z3754,Z5638⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6796 u28 28) u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1427,(R Z7828 u116 116),Z1427,Z1427⟩,(R u120 (R u117 Z2854 117) 120),Z4404⟩,⟨⟨(R u1 Z398 1),(R Z6899 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1734,Z3211,(R (R (R Z4860 u76 76) u106 106) u109 109)⟩,⟨⟨(R u71 Z746 71),Z7282,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1996 7),Z3531,(R (R Z5392 u90 90) u109 109)⟩,⟨⟨Z1088,(R Z7555 u116 116),Z1088,Z1088⟩,(R u107 Z2446 107),Z3840,(R (R Z5687 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6816 u68 68) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1566,(R u57 Z2942 57),(R Z4551 u102 102)⟩,⟨⟨(R Z519 u43 43),(R Z7051 u116 116),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1797,Z3341,(R (R (R Z5197 u86 86) u90 90) u102 102)⟩,⟨⟨(R u65 Z845 65),Z7402,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2055 u48 48) u56 56),Z3611,(R (R (R Z5481 u48 48) u109 109) u112 112)⟩,⟨⟨(R u7 Z1149 7),(R Z7596 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2586,Z3880,(R (R (R Z5769 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6734 u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z7710 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2669,(R (R (R Z4226 u48 48) u86 86) u112 112)⟩,⟨⟨(R u71 Z325 71),(R Z6863 u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1604,(R u57 Z3022 57),Z4692⟩,⟨⟨(R u78 Z679 78),Z7142,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1837,Z3424,(R (R Z5267 u86 86) u102 102)⟩,⟨⟨Z943,Z7478,Z943,Z943⟩,(R u107 Z2224 107),Z3691,(R (R Z5570 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6770 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1373,Z7784,Z1373,Z1373⟩,(R u62 Z2789 62),(R Z4311 u90 90)⟩,⟨⟨(R u7 Z342 7),Z6887,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1692 65),(R (R Z3093 u28 28) u64 64),(R Z4808 u76 76)⟩,⟨⟨(R u7 Z716 7),Z7221,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1945 u46 46),Z3503,(R (R (R Z5333 u48 48) u90 90) u112 112)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z7520 u116 116),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R Z2266 u43 43),Z3776,(R Z5657 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6800 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1447,Z7834,Z1447,Z1447⟩,(R u120 Z2860 120),Z4452⟩,⟨⟨(R u65 Z430 65),Z6948,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1759 u102 102) u106 106),(R Z3234 u64 64),(R (R Z4867 u76 76) u106 106)⟩,⟨⟨Z754,Z7309,Z754,Z754⟩,(R u71 Z2012 71),Z3566,(R (R (R Z5402 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1101 u30 30),Z7572,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 Z2535 121),Z3861,(R (R (R Z5709 u102 102) u106 106) u109 109)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6823 u68 68),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1580,(R u57 Z2946 57),(R Z4567 u106 106)⟩,⟨⟨Z548,Z7071,Z548,Z548⟩,Z1819,Z3355,(R (R Z5206 u86 86) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z7409 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2083,Z3616,Z5494⟩,⟨⟨(R u71 Z1165 71),Z7605,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2613,Z3886,(R Z5778 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5838 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1174 71),Z7615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2635,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z306 7),(R (R Z6841 u28 28) u68 68),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1588,(R u121 Z2957 121),(R (R (R Z4624 u48 48) u109 109) u112 112)⟩,⟨⟨Z561,Z7082,Z561,Z561⟩,Z1824,Z3378,(R Z5229 u86 86)⟩,⟨⟨(R u20 Z879 20),(R Z7421 u116 116),(R u20 Z879 20),(R u20 Z879 20)⟩,(R Z2157 u46 46),Z3644,(R Z5522 u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z6746 u68 68) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1279 121),(R Z7748 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u20 Z2681 20),(R Z4236 u86 86)⟩,⟨⟨(R u71 Z330 71),(R Z6869 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3046 121),(R (R (R Z4774 u76 76) u86 86) u106 106)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z7158,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,Z1855,Z3437,(R (R Z5276 u86 86) u106 106)⟩,⟨⟨Z969,Z7495,Z969,Z969⟩,(R u107 Z2233 107),Z3715,(R Z5603 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6786 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1384,(R Z7817 u116 116),Z1384,Z1384⟩,Z2843,(R (R Z4344 u48 48) u112 112)⟩,⟨⟨(R u71 Z364 71),Z6892,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1703 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R u7 Z725 7),Z7267,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1984 7),Z3519,(R (R (R Z5356 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1046 u53 53),Z7536,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2320 u46 46),Z3787,(R Z5666 u106 106)⟩⟩,⟨⟨⟨Z163,(R (R Z6808 u28 28) u68 68),Z163,Z163⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7840 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R Z461 u14 14),Z6965,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1764 u102 102) u106 106),(R Z3263 u125 125),(R (R (R Z4888 u48 48) u76 76) u112 112)⟩,⟨⟨(R u78 Z798 78),Z7377,(R u78 Z798 78),(R u78 Z798 78)⟩,(R u71 Z2021 71),Z3575,Z5425⟩,⟨⟨(R u7 Z1137 7),(R Z7589 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 (R u117 Z2550 117) 121),Z3873,(R (R (R Z5732 u48 48) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5856,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z1193 20),Z7620,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2659,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z6850 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1592,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R Z620 u14 14),Z7096,(R Z620 u14 14),(R Z620 u14 14)⟩,Z1828,Z3385,(R (R (R Z5251 u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7466 u116 116),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u107 Z2216 107),Z3651,Z5527⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6757 u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1312 u28 28),(R Z7755 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u117 Z2758 117),(R Z4266 u90 90)⟩,⟨⟨Z334,(R Z6874 u68 68),Z334,Z334⟩,Z1649,(R u121 (R u107 Z3056 107) 121),(R (R Z4783 u76 76) u86 86)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z7170 u116 116),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,Z1893,Z3446,(R (R (R Z5293 u48 48) u86 86) u112 112)⟩,⟨⟨(R u20 Z976 20),Z7500,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u107 Z2240 107),Z3737,(R (R (R Z5625 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6793 u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1390,Z7822,Z1390,Z1390⟩,(R Z2851 u53 53),(R Z4380 u102 102)⟩,⟨⟨Z387,Z6896,Z387,Z387⟩,Z1724,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨(R u71 Z740 71),Z7279,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1992 7),Z3525,(R (R Z5367 u90 90) u102 102)⟩,⟨⟨(R Z1070 u86 86),Z7547,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R Z2426 u43 43) u48 48),Z3825,(R (R (R Z5680 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6812 u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1553,(R u57 Z2939 57),(R (R (R Z4528 u48 48) u102 102) u112 112)⟩,⟨⟨Z514,Z7039,Z514,Z514⟩,(R Z1789 u43 43),Z3328,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z7386 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2031,Z3606,Z5449⟩,⟨⟨(R u7 Z1145 7),(R Z7593 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2582,Z3877,(R (R (R (R Z5761 u48 48) u106 106) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6724 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1229 u84 84) u86 86),Z7631,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R Z2664 u116 116),(R (R Z4216 u86 86) u106 106)⟩,⟨⟨(R u71 Z321 71),(R Z6858 u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1598,(R u62 (R u57 Z2972 57) 62),Z4676⟩,⟨⟨(R u78 Z628 78),(R Z7105 u116 116),(R u78 Z628 78),(R u78 Z628 78)⟩,Z1834,Z3412,(R (R (R (R Z5261 u48 48) u86 86) u102 102) u112 112)⟩,⟨⟨Z917,Z7475,Z917,Z917⟩,(R u107 Z2221 107),Z3677,(R Z5560 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6762 u68 68) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1363 u28 28),(R Z7780 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4292 u90 90)⟩,⟨⟨(R u7 Z339 7),Z6884,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1666 1),(R u121 (R u107 Z3060 107) 121),(R (R Z4803 u76 76) u106 106)⟩,⟨⟨(R u7 Z710 7),Z7203,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1928,Z3471,(R Z5302 u86 86)⟩,⟨⟨(R u20 Z983 20),Z7513,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2257,Z3756,(R (R Z5653 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6797 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7830 u116 116),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u120 (R u117 Z2855 117) 120),Z4420⟩,⟨⟨(R u65 Z415 65),Z6900,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1736,Z3231,(R (R (R (R Z4861 u48 48) u76 76) u106 106) u112 112)⟩,⟨⟨(R u71 Z748 71),(R Z7290 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1997 7),Z3534,(R (R (R Z5397 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1097 u30 30),Z7556,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R Z2451 u109 109) u112 112),Z3854,(R (R Z5688 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6817 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1574,(R u57 Z2943 57),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u107 Z535 107),Z7062,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u107 Z1799 107),Z3351,(R (R (R Z5198 u86 86) u90 90) u106 106)⟩,⟨⟨(R u65 Z847 65),Z7404,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u120 Z2062 120),Z3612,(R Z5482 u109 109)⟩,⟨⟨(R u71 Z1158 71),Z7598,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2596,Z3881,(R (R (R Z5772 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6735 u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),Z7713,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u20 Z2670 20),(R (R (R Z4227 u48 48) u86 86) u112 112)⟩,⟨⟨(R u71 Z326 71),(R Z6864 u68 68),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1605,(R u57 Z3029 57),Z4704⟩,⟨⟨(R u78 Z680 78),(R Z7150 u116 116),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1838,Z3425,(R (R (R Z5269 u86 86) u106 106) u109 109)⟩,⟨⟨(R Z964 u84 84),Z7489,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u107 Z2225 107),Z3696,(R (R Z5571 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6772 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1375,(R Z7785 u116 116),Z1375,Z1375⟩,(R u62 Z2790 62),Z4316⟩,⟨⟨(R u7 Z343 7),Z6888,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1694 65),(R (R Z3094 u28 28) u64 64),(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z719 7),Z7224,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1948 u46 46),Z3505,(R Z5334 u90 90)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z7523 u28 28),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R u107 Z2276 107),Z3778,(R Z5658 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6801 u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1461,(R Z7835 u116 116),Z1461,Z1461⟩,(R u117 Z2862 117),(R Z4472 u102 102)⟩,⟨⟨(R u65 Z431 65),Z6950,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1760 u102 102) u106 106),Z3257,(R (R (R (R Z4876 u48 48) u76 76) u109 109) u112 112)⟩,⟨⟨Z758,(R Z7322 u28 28),Z758,Z758⟩,(R u71 Z2013 71),Z3568,(R Z5403 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z7578 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 (R u117 Z2538 117) 121),Z3862,(R (R (R (R Z5710 u48 48) u102 102) u106 106) u112 112)⟩⟩,⟨⟨⟨Z270,(R (R Z6829 u28 28) u68 68),Z270,Z270⟩,Z1581,(R u57 Z2947 57),(R Z4570 u106 106)⟩,⟨⟨Z550,Z7073,Z550,Z550⟩,Z1820,Z3359,(R (R Z5207 u86 86) u90 90)⟩,⟨⟨(R u65 Z856 65),Z7410,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),Z3619,Z5498⟩,⟨⟨(R u71 Z1167 71),Z7606,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2619,(R (R Z3984 u76 76) u86 86),(R (R (R Z5821 u48 48) u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5841 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1175 71),(R Z7616 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2655,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z314 7),(R (R Z6842 u28 28) u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1589,(R u121 Z2961 121),(R Z4627 u109 109)⟩,⟨⟨Z564,Z7086,Z564,Z564⟩,Z1825,Z3380,(R Z5241 u86 86)⟩,⟨⟨Z882,Z7428,Z882,Z882⟩,(R Z2159 u46 46),Z3645,(R Z5524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6750 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1280 121),(R (R Z7752 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u20 Z2682 20),(R Z4248 u86 86)⟩,⟨⟨(R u71 Z331 71),(R Z6871 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1637,(R u121 (R u107 Z3047 107) 121),(R (R (R Z4776 u76 76) u86 86) u109 109)⟩,⟨⟨(R u78 Z689 78),Z7159,(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1866 u68 68),Z3441,(R (R (R (R Z5285 u48 48) u86 86) u109 109) u112 112)⟩,⟨⟨(R u20 Z971 20),Z7496,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u107 Z2234 107),Z3729,(R Z5606 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6787 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1385,Z7818,Z1385,Z1385⟩,(R (R Z2848 u53 53) u56 56),Z4350⟩,⟨⟨(R u71 Z368 71),Z6893,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1704 65),(R (R Z3121 u116 116) u122 122),(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z7270 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1986 7),Z3521,(R Z5357 u90 90)⟩,⟨⟨(R Z1049 u53 53),Z7538,(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2401,Z3789,(R Z5667 u106 106)⟩⟩,⟨⟨⟨Z194,(R Z6809 u68 68),Z194,Z194⟩,⟨(R (R Z1497 u94 94) u125 125),Z7841,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R Z462 u14 14),Z6976,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1771,Z3317,(R Z4889 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z7383,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u71 Z2022 71),Z3579,Z5437⟩,⟨⟨(R u7 Z1139 7),(R Z7590 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u117 Z2551 117) 121),Z3874,(R Z5738 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6713 u68 68),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1196,(R Z7621 u116 116),Z1196,Z1196⟩,(R Z2660 u116 116),(R (R Z4192 u86 86) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z6853 u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1594,(R u62 (R u57 Z2966 57) 62),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R Z621 u14 14),(R Z7097 u28 28),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1830,Z3386,(R Z5252 u86 86)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7468,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u107 Z2217 107),Z3661,Z5530⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6758 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7756 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u117 Z2761 117),(R (R (R Z4285 u48 48) u90 90) u112 112)⟩,⟨⟨(R u7 Z335 7),(R (R Z6876 u68 68) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z3057 121),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z7182,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R Z1894 u53 53),Z3449,(R (R (R Z5296 u48 48) u86 86) u112 112)⟩,⟨⟨(R u20 Z977 20),Z7501,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u107 Z2241 107),Z3750,(R (R Z5633 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6794 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1391,Z7823,Z1391,Z1391⟩,(R u120 (R u117 Z2852 117) 120),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u1 Z389 1),Z6897,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1726,(R u62 Z3181 62),(R (R Z4853 u76 76) u102 102)⟩,⟨⟨(R u71 Z742 71),Z7280,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1993 7),Z3528,(R (R (R (R Z5375 u48 48) u90 90) u106 106) u112 112)⟩,⟨⟨Z1079,(R Z7550 u116 116),Z1079,Z1079⟩,(R Z2427 u43 43),Z3830,(R Z5682 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6813 u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1557,(R u57 Z2940 57),(R Z4531 u102 102)⟩,⟨⟨(R Z515 u43 43),Z7040,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1790 u43 43),Z3337,(R (R Z5195 u86 86) u90 90)⟩,⟨⟨(R u65 Z840 65),Z7387,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2052 u48 48),Z3608,(R (R (R Z5457 u48 48) u102 102) u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z7594 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2584,Z3878,(R (R Z5762 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6725 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R Z7676 u116 116),Z1235,Z1235⟩,Z2665,(R (R Z4223 u86 86) u109 109)⟩,⟨⟨(R u71 Z322 71),(R Z6859 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1600,(R u57 Z3019 57),Z4688⟩,⟨⟨(R u78 Z631 78),(R Z7131 u28 28),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1835,Z3413,(R (R Z5262 u86 86) u102 102)⟩,⟨⟨(R u20 Z922 20),Z7476,(R u20 Z922 20),(R u20 Z922 20)⟩,(R u107 Z2222 107),Z3689,(R (R Z5566 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6765 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,Z7782,Z1369,Z1369⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4294 u90 90)⟩,⟨⟨(R u7 Z340 7),Z6885,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1672 1),Z3071,(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u7 Z713 7),Z7204,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1931,Z3472,(R (R (R Z5320 u48 48) u90 90) u112 112)⟩,⟨⟨(R u20 Z986 20),Z7515,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2258,Z3757,(R (R Z5655 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6798 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7831,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u120 Z2856 120),(R (R Z4443 u48 48) u112 112)⟩,⟨⟨(R u65 Z424 65),Z6918,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1741,(R Z3232 u64 64),(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R u71 Z749 71),Z7301,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2007 71),Z3563,(R (R (R Z5398 u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1098 u30 30),(R Z7559 u116 116),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2507,Z3858,(R (R Z5691 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6820 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1578,(R u57 Z2944 57),(R (R (R Z4562 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z540 u76 76),Z7068,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1814,Z3352,(R (R (R Z5200 u86 86) u90 90) u109 109)⟩,⟨⟨(R u65 Z849 65),Z7405,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u120 Z2075 120),Z3613,(R (R Z5488 u48 48) u112 112)⟩,⟨⟨(R u71 Z1161 71),Z7599,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3882,(R (R (R Z5773 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6739 u68 68),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R Z7716 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u20 Z2675 20),(R (R (R Z4228 u48 48) u86 86) u112 112)⟩,⟨⟨(R u71 Z327 71),(R Z6865 u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1606,(R u57 Z3031 57),Z4708⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z7152,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,Z1845,Z3427,(R (R (R (R Z5270 u48 48) u86 86) u106 106) u112 112)⟩,⟨⟨(R Z966 u84 84),Z7490,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u107 Z2226 107),Z3708,Z5572⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6773 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1376,Z7798,Z1376,Z1376⟩,(R u62 Z2792 62),Z4322⟩,⟨⟨(R u7 Z344 7),Z6889,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1695 65),(R (R Z3097 u28 28) u64 64),(R Z4832 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z7225 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1949 u46 46),Z3509,(R (R Z5342 u90 90) u106 106)⟩,⟨⟨Z1023,(R Z7525 u28 28),Z1023,Z1023⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3780,(R Z5661 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z6804 u68 68) u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1469 u30 30),Z7837,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u117 Z2865 117),(R Z4474 u106 106)⟩,⟨⟨Z436,(R Z6957 u116 116),Z436,Z436⟩,(R Z1761 u102 102),(R (R Z3258 u125 125) u128 128),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R Z779 u14 14),Z7326,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u71 Z2016 71),Z3569,(R Z5406 u90 90)⟩,⟨⟨Z1129,Z7582,Z1129,Z1129⟩,(R u121 Z2541 121),Z3864,(R (R Z5711 u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z6832 u68 68),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1582,(R u57 Z2948 57),(R Z4584 u106 106)⟩,⟨⟨Z551,Z7076,Z551,Z551⟩,Z1821,Z3372,(R (R Z5211 u86 86) u102 102)⟩,⟨⟨Z864,(R Z7413 u28 28),Z864,Z864⟩,(R u121 (R u107 Z2125 107) 121),Z3620,Z5502⟩,⟨⟨(R u71 Z1169 71),(R Z7610 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2620,(R Z3996 u76 76),(R (R (R Z5822 u48 48) u109 109) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17180 ok17180)
