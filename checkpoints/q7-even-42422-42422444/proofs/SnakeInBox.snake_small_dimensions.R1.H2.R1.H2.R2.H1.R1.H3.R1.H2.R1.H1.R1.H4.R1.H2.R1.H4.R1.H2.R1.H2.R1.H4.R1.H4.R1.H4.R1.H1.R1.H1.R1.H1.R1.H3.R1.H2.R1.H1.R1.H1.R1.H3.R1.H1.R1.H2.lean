import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7114276875) (lf 1071965575314260038) (lf 57349)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332377) (lf 131949851967578) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 7305541231908302716936) (lf 3227943) (lf 3227943))) (node (node (lf 106507) (lf 7114014744) (lf 106507) (lf 106507)) (node (lf 532539) (lf 868442) (lf 532539) (lf 532539)) (node (lf 15504007363) (lf 134702523580428) (lf 15504007363) (lf 15504007363)) (node (lf 3408225) (lf 891813890416492552) (lf 3408225) (lf 3408225))) (node (node (lf 84023517546404981246148614) (lf 8265105201110486532124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12027664488512300269574) (lf 8855473083357955145782) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110620845065368920025317422) (lf 1130512368456482842) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 8455913483) (lf 7969786154746709934100) (lf 8455913483) (lf 8455913483))) (node (node (lf 8338730055520019054755) (lf 1035953265466703912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 8265105227498765598796) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264484952) (lf 1130522265537675312) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1106026) (lf 7453277329477995986980) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1138823) (lf 126452897759334) (lf 999917871512141912) (lf 1138823)) (node (lf 1450033) (lf 15033172026) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 792708304429301768) (lf 3359031) (lf 3359031))) (node (node (lf 95118293049477) (lf 117656200593432) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565935550622) (lf 131956831289446) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616135) (lf 1130488178797658132) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391851) (lf 1071931485487693832) (lf 3391851) (lf 3391851))) (node (node (lf 86871888846986) (lf 14227767336) (lf 86871888846986) (lf 86871888846986)) (node (lf 14564253833) (lf 116554273030202) (lf 14564253833) (lf 14564253833)) (node (lf 16175194349) (lf 1130512369127571492) (lf 16175194349) (lf 16175194349)) (node (lf 116557292929064) (lf 972867685371379734) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 88859811120685952419553286) (lf 112161729380396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 16845832296) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 100064887128118) (lf 792724800862027814) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 1409392645) (lf 327704) (lf 1409392645) (lf 1409392645)) (node (lf 3691405331) (lf 136352327729216) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701903) (lf 1130494775062216712) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227975) (lf 6125057697579801018376) (lf 3227975) (lf 3227975))) (node (node (lf 1302663) (lf 1117024657037197336) (lf 1302663) (lf 1302663)) (node (lf 5033746499) (lf 1080963973643714614) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 134700107366420) (lf 62129454243941) (lf 62129454243941)) (node (lf 3252619) (lf 972854491231731724) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 126450682773544) (lf 4228112411) (lf 4228112411)) (node (lf 112163810721930) (lf 131948912394298) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023651) (lf 1130512369261789222) (lf 2023651) (lf 2023651)) (node (lf 94561892663303) (lf 118759604551702) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 57727112224777) (lf 8486322023603420708908) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 1035945568885227606) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 1103492972668338246) (lf 3178761) (lf 3178761)) (node (lf 9329164346) (lf 891803992664358950) (lf 9329164346) (lf 9329164346)))) (node (node (node (lf 73735) (lf 475160) (lf 73735) (lf 73735)) (node (lf 1107989974287311014) (lf 126458065109076) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 193520556818520) (lf 134699302060040) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490133) (lf 7969741112153366380552) (lf 3490133) (lf 3490133))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 11953940565910645915652) (lf 954863185017077814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630363545428901930) (lf 138002265882646) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506559) (lf 738671705165316116) (lf 3506559) (lf 3506559))) (node (node (lf 15033958558) (lf 1008923970718318632) (lf 15033958558) (lf 15033958558)) (node (lf 15906480269) (lf 8486529200181396406336) (lf 15906480269) (lf 15906480269)) (node (lf 8121147479) (lf 1130522265135022122) (lf 8121147479) (lf 8121147479)) (node (lf 14228185172) (lf 101165405372442) (lf 14228185172) (lf 14228185172))) (node (node (lf 11476942986) (lf 954857687458938924) (lf 11476942986) (lf 11476942986)) (node (lf 122610110881991) (lf 1117010363385987158) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 1103503968992739416) (lf 3326223) (lf 3326223)) (node (lf 112158642372619) (lf 972878686393663536) (lf 112158642372619) (lf 112158642372619))))) (node (node (node (node (lf 286727) (lf 8456454155) (lf 118759604682840) (lf 286727)) (node (lf 1062944631225090188) (lf 12214550582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900403601495457816) (lf 8855464099248444571744) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3408169) (lf 6051198663690790535176) (lf 3408169) (lf 3408169))) (node (node (lf 1155211) (lf 963886874261880856) (lf 1155211) (lf 1155211)) (node (lf 532509) (lf 125359358771296) (lf 532509) (lf 532509)) (node (lf 57731139018789) (lf 1103490769752735756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375461) (lf 7305766411889671651336) (lf 3375461) (lf 3375461))) (node (node (lf 48929945346069) (lf 94561892663336) (lf 48929945346069) (lf 48929945346069)) (node (lf 98531217821735768159698950) (lf 100064014712886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 137999044902938) (lf 131957436235982) (lf 131957436235982)) (node (lf 963856091224653852) (lf 999900282278887444) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 125905692565637) (lf 126450951569448) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101190349) (lf 1026932873683042380) (lf 15101190349) (lf 15101190349)) (node (lf 136905775325369) (lf 138000521297968) (lf 136905775325369) (lf 136905775325369)) (node (lf 16644104312) (lf 972878685588357156) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1204363) (lf 126452897923174) (lf 1204363) (lf 1204363)) (node (lf 91880723694654925561987088) (lf 16107044922) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558295504352788506) (lf 1117024657037197418) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 891787497707847688) (lf 3211583) (lf 3211583))) (node (node (lf 918820095354028164) (lf 1035951066443415576) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819284126) (lf 16643981418) (lf 12819284126) (lf 12819284126)) (node (lf 108203214782563847118798918) (lf 1130496974890811412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244399) (lf 6124985642184786214924) (lf 3244399) (lf 3244399))) (node (node (lf 15944730714125) (lf 15301640232) (lf 15944730714125) (lf 15944730714125)) (node (lf 118760544960648) (lf 117654858416186) (lf 118760544960648) (lf 118760544960648)) (node (lf 974947) (lf 1103503965503078436) (lf 974947) (lf 974947)) (node (lf 123154362794024) (lf 101166210138134) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 126455045701766) (lf 123156845821996) (lf 126455045701766) (lf 126455045701766)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139)) (node (lf 6040272907) (lf 891813892429758502) (lf 6040272907) (lf 6040272907)))) (node (node (node (lf 4630814725) (lf 6040125464) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 13690945612) (lf 1499191) (lf 1499191)) (node (lf 69825364418639) (lf 134702523547656) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195211) (lf 7305649318299359805448) (lf 3195211) (lf 3195211))) (node (node (lf 1140957193) (lf 94568469331996) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 7822284278442500816950) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243881) (lf 137999715434518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 963875879145439272) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199620) (lf 7896125303430559924288) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056403) (lf 134701315325990) (lf 2056403) (lf 2056403)) (node (lf 1116987274916986924) (lf 972881979022753814) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 1400875) (lf 94564040261676) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 117656200626262) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 1130525565549002822) (lf 3293449) (lf 3293449)) (node (lf 105562176700480) (lf 8781623047872106397734) (lf 105562176700480) (lf 105562176700480)))) (node (node (node (lf 1122439) (lf 14362001432) (lf 1122439) (lf 1122439)) (node (lf 136352328261814) (lf 14228111444) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 1103463281961631756) (lf 15101321433) (lf 15101321433)) (node (lf 3178841) (lf 7010528434717234380808) (lf 3178841) (lf 3178841))) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907840311491) (lf 9150548930943806783542) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 16442523670) (lf 16175177933) (lf 16175177933)) (node (lf 9328459800) (lf 972858889278242836) (lf 9328459800) (lf 9328459800))) (node (node (lf 2885984291) (lf 123151745499176) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 1035933474525855808) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 1130534359763107882) (lf 8523800631) (lf 8523800631)) (node (lf 14362402902) (lf 828753601907441700) (lf 14362402902) (lf 14362402902))) (node (node (lf 26941055131661) (lf 1035922479141044268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568621101266) (lf 1117010363788755030) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227927) (lf 1130534362850115672) (lf 3227927) (lf 3227927)) (node (lf 116556688949259) (lf 882809992917844030) (lf 116556688949259) (lf 116556688949259))))) (node (node (node (node (lf 548883) (lf 123152416636939) (lf 8781560015069509140550) (lf 548883)) (node (lf 4228259887) (lf 12214681654) (lf 4228259887) (lf 4228259887)) (node (lf 15101272279) (lf 123153758896224) (lf 15101272279) (lf 15101272279)) (node (lf 3244331) (lf 7453151213295266594824) (lf 3244331) (lf 3244331))) (node (node (lf 1155085) (lf 1080980466318344216) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 136354475212896) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727093284) (lf 1103500665357533196) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3506533) (lf 7453376393276635529224) (lf 3506533) (lf 3506533))) (node (node (lf 1269787) (lf 1035922479140667432) (lf 1269787) (lf 1269787)) (node (lf 15503909063) (lf 105559156588602) (lf 15503909063) (lf 15503909063)) (node (lf 131957436235982) (lf 1130496975964553252) (lf 131957436235982) (lf 131957436235982)) (node (lf 1138728) (lf 972858890352525332) (lf 1138728) (lf 1138728))) (node (node (lf 125355399856260) (lf 131948912394280) (lf 125355399856260) (lf 125355399856260)) (node (lf 16175079631) (lf 8486466160781729382484) (lf 16175079631) (lf 16175079631)) (node (lf 136905573990584) (lf 134703329247300) (lf 136905573990584) (lf 136905573990584)) (node (lf 1032203) (lf 972867686445547556) (lf 1032203) (lf 1032203)))) (node (node (node (lf 1597587) (lf 136348770959466) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 74773770190856) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 123153758814232) (lf 253969) (lf 253969)) (node (lf 106115691389105) (lf 16644030584) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 138001058529300) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 7010429357724455305228) (lf 3375473) (lf 3375473))) (node (node (lf 86322065875085) (lf 16643981352) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 7114276922) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987)) (node (lf 126453166161960) (lf 1071947978161569814) (lf 126453166161960) (lf 126453166161960))) (node (node (lf 26940786663461) (lf 131952938975276) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 134702925938750) (lf 3293443) (lf 3293443)) (node (lf 125353654517818) (lf 101166210678822) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 13221568645) (lf 11543085080) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 13691076684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162911) (lf 1103490769484300296) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342667) (lf 738665112659066888) (lf 3342667) (lf 3342667))) (node (node (lf 1543675923) (lf 8412490002516081475612) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 8412580088802280210486) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 138000520839190) (lf 66527500738601) (lf 66527500738601)) (node (lf 3187075) (lf 747674510937079820) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 1080976068271767592) (lf 12819095707) (lf 12819095707)) (node (lf 13758980293) (lf 918839885556187200) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 1103478677137915946) (lf 1728691) (lf 1728691)) (node (lf 1105978) (lf 999917870841004054) (lf 1105978) (lf 1105978))) (node (node (lf 58827831861283) (lf 94566456180780) (lf 58827831861283) (lf 58827831861283)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1130534361642156102) (lf 3244301) (lf 3244301)) (node (lf 1035933476740448320) (lf 7453277332776530870314) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 22541666230281) (lf 15435874328) (lf 22541666230281) (lf 22541666230281)) (node (lf 16644571321) (lf 126458199326806) (lf 16644571321) (lf 16644571321)) (node (lf 1843417) (lf 1130488178260787212) (lf 1843417) (lf 1843417)) (node (lf 3391835) (lf 8191120055436793167880) (lf 3391835) (lf 3391835))) (node (node (lf 116558232961156) (lf 7822239228152575868956) (lf 116558232961156) (lf 116558232961156)) (node (lf 15369674949) (lf 100064014581814) (lf 15369674949) (lf 15369674949)) (node (lf 15906480301) (lf 1130494776270176282) (lf 15906480301) (lf 15906480301)) (node (lf 105562176487448) (lf 7969732111551181389844) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 11476967587) (lf 131948912263208) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 105561572851776) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 1130507971886301232) (lf 16712130791) (lf 16712130791)) (node (lf 1138778) (lf 747687705076613156) (lf 1138778) (lf 1138778))) (node (node (lf 26941055082509) (lf 1008900882987483180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1117015860944044122) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 134706147213416) (lf 3490073) (lf 3490073)) (node (lf 1035945571368353878) (lf 999903583229689918) (lf 1035945571368353878) (lf 1035945571368353878))))) (node (node (node (node (lf 1138821) (lf 1080989264223535204) (lf 999907975907491910) (lf 1138821)) (node (lf 7449468971) (lf 13690830906) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 8855473108646722584676) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 693629111150755848) (lf 3178801) (lf 3178801))) (node (node (lf 42334217805837) (lf 1026938369496236056) (lf 42334217805837) (lf 42334217805837)) (node (lf 96114251527134608856825886) (lf 131956697071716) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099004218327990436) (lf 1103512759985618956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 8191264170624869285896) (lf 3457383) (lf 3457383))) (node (node (lf 85231410240267290920763402) (lf 12214255656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14564253893) (lf 105561572507706) (lf 14564253893) (lf 14564253893)) (node (lf 202317723713640) (lf 138001058660388) (lf 202317723713640) (lf 202317723713640)) (node (lf 9060171816) (lf 999883785980035094) (lf 9060171816) (lf 9060171816))) (node (node (lf 56628540153895) (lf 131949851967528) (lf 56628540153895) (lf 56628540153895)) (node (lf 1974497) (lf 1008922871206723668) (lf 1974497) (lf 1974497)) (node (lf 2007261) (lf 134704671424600) (lf 2007261) (lf 2007261)) (node (lf 963870384875814966) (lf 828759099599880230) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 872488965) (lf 131950724497520) (lf 872488965) (lf 872488965)) (node (lf 131954281685164) (lf 125357211287616) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332690034775) (lf 137997836271624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 7010456377123196321800) (lf 3195205) (lf 3195205))) (node (node (lf 647215) (lf 125352782102552) (lf 647215) (lf 647215)) (node (lf 106115624272048) (lf 1008906378532044854) (lf 106115624272048) (lf 106115624272048)) (node (lf 1071983720075411622) (lf 1130512368053829652) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3482023) (lf 7969660049559096819724) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 100064014286888) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 125352782102586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 138001058676774) (lf 2007267) (lf 2007267)) (node (lf 136348770959400) (lf 96764002959382) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 57727649128487) (lf 7527091331768779194412) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522515988) (lf 9150666041026793046100) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3482023) (lf 1103503967650562116) (lf 3482023) (lf 3482023)) (node (lf 131948912001035) (lf 882796793409601574) (lf 131948912001035) (lf 131948912001035)))) (node (node (node (lf 11074183301) (lf 1008900880973791256) (lf 11074183301) (lf 11074183301)) (node (lf 855785096552530086) (lf 117661971955796) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123160269275294) (lf 1103500665089097736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 828753600028393480) (lf 3375445) (lf 3375445))) (node (node (lf 12013707411) (lf 112160655638556) (lf 12013707411) (lf 12013707411)) (node (lf 55530505150531) (lf 864791192469504054) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282196226605860044840) (lf 134703328296982) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3383707) (lf 792710507210866700) (lf 3383707) (lf 3383707))) (node (node (lf 15101075615) (lf 1026937269984591912) (lf 15101075615) (lf 15101075615)) (node (lf 112713566560397) (lf 963875880487796800) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1130511270018580522) (lf 2007253) (lf 2007253)) (node (lf 12885426187) (lf 6272631660065350516762) (lf 12885426187) (lf 12885426187))) (node (node (lf 90068884532267569981440010) (lf 7896161321232462676012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641372183) (lf 9150611998930776129622) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 134703731245130) (lf 3211535) (lf 3211535)) (node (lf 1116998270033264704) (lf 972870984980430890) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 9740061028098481635332) (lf 1032216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3959775259) (lf 14362329174) (lf 3959775259) (lf 3959775259)) (node (lf 7181492323) (lf 1103475376589717516) (lf 7181492323) (lf 7181492323)) (node (lf 3244383) (lf 7969786148149640167432) (lf 3244383) (lf 3244383))) (node (node (lf 30238650343447) (lf 819740902544556060) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289221) (lf 1008906380545622070) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574823) (lf 138001058578458) (lf 69826572574823) (lf 69826572574823)) (node (lf 126453166161944) (lf 7969741118750436147220) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 12013854883) (lf 1035951066443415592) (lf 12013854883) (lf 12013854883)) (node (lf 1958095) (lf 8265096220299510841420) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 1130512369932877872) (lf 16577781943) (lf 16577781943)) (node (lf 15301640203) (lf 7969759141945038684196) (lf 15301640203) (lf 15301640203))) (node (node (lf 130303739125901) (lf 1080958476085968940) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769431) (lf 1080990361923141722) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 5682227753418909384712) (lf 3277083) (lf 3277083)) (node (lf 1117010364661170262) (lf 107764488405060) (lf 1117010364661170262) (lf 1117010364661170262)))))) (node (node (node (node (node (lf 155653) (lf 9329000538) (lf 972888582535184458) (lf 155653)) (node (lf 792728653582860428) (lf 112162400469046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865689) (lf 136347898544218) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260711) (lf 7453115184498247565320) (lf 3260711) (lf 3260711))) (node (node (lf 221195) (lf 8456192024) (lf 221195) (lf 221195)) (node (lf 483373) (lf 16107044954) (lf 483373) (lf 483373)) (node (lf 15504007331) (lf 138001058463756) (lf 15504007331) (lf 15504007331)) (node (lf 3440993) (lf 972878683709308936) (lf 3440993) (lf 3440993))) (node (node (lf 84023517546408279848181766) (lf 85770363420700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12027736546106338197510) (lf 9150620988537844842550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332299202606) (lf 1130514567479771162) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 9329164312) (lf 792714905257377812) (lf 9329164312) (lf 9329164312))) (node (node (lf 1351717) (lf 1080989262411497512) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 1103503966308384816) (lf 206716307161192) (lf 206716307161192)) (node (lf 868363) (lf 7969786163542802956324) (lf 868363) (lf 868363)))) (node (node (node (lf 1204359) (lf 126453166194790) (lf 1071975465952804952) (lf 1204359)) (node (lf 26941189365801) (lf 15301640250) (lf 26941189365801) (lf 26941189365801)) (node (lf 1558297154224275530) (lf 1117019159479009382) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 101164196741128) (lf 3424567) (lf 3424567))) (node (node (lf 112711552835717) (lf 7114276888) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886466742) (lf 136354877866086) (lf 12886466742) (lf 12886466742)) (node (lf 61029942616103) (lf 1103472078591655956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441003) (lf 666609712141336588) (lf 3441003) (lf 3441003))) (node (node (lf 85772310036618) (lf 14362001448) (lf 85772310036618) (lf 85772310036618)) (node (lf 1777861) (lf 1008922871206674490) (lf 1777861) (lf 1777861)) (node (lf 132507192107185) (lf 1103492970386636836) (lf 132507192107185) (lf 132507192107185)) (node (lf 117656804573224) (lf 999889283538255894) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 1008922873220038740) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640382) (lf 138004682702958) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 1080963975456096310) (lf 8781442903887011250214) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 2483134469) (lf 3892641816) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 12885934144) (lf 12282388643) (lf 12282388643)) (node (lf 69825364451415) (lf 1130496974085505032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 6493992579054663139336) (lf 3260743) (lf 3260743))) (node (node (lf 1695879) (lf 136347898544152) (lf 1695879) (lf 1695879)) (node (lf 13356277955) (lf 1116992771199549494) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 137998642249748) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375481) (lf 6051225687487578062860) (lf 3375481) (lf 3375481))) (node (node (lf 6375596059) (lf 7114014760) (lf 6375596059) (lf 6375596059)) (node (lf 113263322349706) (lf 8456585274) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635)) (node (lf 94567328596012) (lf 122058139484182) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 57727649128457) (lf 819749697295401004) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307415701) (lf 117654858448982) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 1130514570432561222) (lf 3211529) (lf 3211529)) (node (lf 918839886160166976) (lf 8781559997477323096102) (lf 918839886160166976) (lf 918839886160166976)))) (node (node (node (lf 188423) (lf 12885426200) (lf 188423) (lf 188423)) (node (lf 1107989974220161190) (lf 14227947604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818520) (lf 137997836943368) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 8191102041038283653128) (lf 3539285) (lf 3539285))) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295802051) (lf 8265105215404137693238) (lf 14295802051) (lf 14295802051)) (node (lf 1630361895557480490) (lf 134704670638102) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539327) (lf 747678904554274836) (lf 3539327) (lf 3539327))) (node (node (lf 15033958556) (lf 1026938369496236072) (lf 15033958556) (lf 15033958556)) (node (lf 8707854107422429315212) (lf 1026926275271098432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447)) (node (lf 14227767307) (lf 8191210137324945391642) (lf 14227767307) (lf 14227767307))) (node (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 117656200757334) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 1130525566756962392) (lf 3195157) (lf 3195157)) (node (lf 963886877550231636) (lf 101166881767472) (lf 963886877550231636) (lf 963886877550231636))))) (node (node (node (node (lf 286731) (lf 9329164378) (lf 1071975470918910040) (lf 286731)) (node (lf 1062946280693858444) (lf 123157516910646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509781) (lf 9150612004428334268512) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457321) (lf 6124985639985762959368) (lf 3457321) (lf 3457321))) (node (node (lf 1269899) (lf 1008922871206674456) (lf 1269899) (lf 1269899)) (node (lf 368669) (lf 126458870415456) (lf 368669) (lf 368669)) (node (lf 1603338648727339076) (lf 1130512367516958732) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391845) (lf 7453340364479616499720) (lf 3391845) (lf 3391845))) (node (node (lf 48929945346057) (lf 864785690750451752) (lf 48929945346057) (lf 48929945346057)) (node (lf 14430036163) (lf 1080963974583681078) (lf 14430036163) (lf 14430036163)) (node (lf 16108085478) (lf 1130534358689366042) (lf 16108085478) (lf 16108085478)) (node (lf 1116978478823964700) (lf 101165002719252) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 94569074278532) (lf 1080990361923141672) (lf 94569074278532) (lf 94569074278532)) (node (lf 16174932173) (lf 963886874530332756) (lf 16174932173) (lf 16174932173)) (node (lf 136905708437720) (lf 1130534360165761072) (lf 136905708437720) (lf 136905708437720)) (node (lf 16643981323) (lf 999900283352629284) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1335435) (lf 126452293746699) (lf 1335435) (lf 1335435)) (node (lf 91882494582086001678942224) (lf 16643981370) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101305045) (lf 136347898544234) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 909801896485765128) (lf 3244351) (lf 3244351))) (node (node (lf 918828891447050372) (lf 123152416636952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581121) (lf 1032298) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 1103478675661520916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391))) (node (node (lf 1946329101) (lf 15435874344) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 117656200593466) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 1130525563267301412) (lf 974931) (lf 974931)) (node (lf 123154631229480) (lf 972868784883023894) (lf 123154631229480) (lf 123154631229480))) (node (node (lf 1035927981061849222) (lf 125355869110316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 1026937271729553492) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1103500668712976446) (lf 3227907) (lf 3227907)) (node (lf 9328869434) (lf 909828290939273254) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 9463472261) (lf 123151745089560) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 123158993305676) (lf 34638307680295) (lf 34638307680295)) (node (lf 105784551419033653416149022) (lf 138001058430984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 7453223270889304653832) (lf 3244363) (lf 3244363))) (node (node (lf 3288473613) (lf 774704901707366428) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 7896071254737473241142) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 137999849668630) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473785) (lf 7969732107153134878732) (lf 3473785) (lf 3473785))) (node (node (lf 1302683) (lf 105559156588584) (lf 1302683) (lf 1302683)) (node (lf 182524098199564) (lf 8486421113790339317824) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056371) (lf 137999850209318) (lf 2056371) (lf 2056371)) (node (lf 12214919222) (lf 999903577189629974) (lf 12214919222) (lf 12214919222))) (node (node (lf 58827026571307) (lf 1035922479140782124) (lf 58827026571307) (lf 58827026571307)) (node (lf 9002984002601856041108) (lf 8412724221582542372950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 134703462809670) (lf 3326217) (lf 3326217)) (node (lf 1026926277217255488) (lf 999890383721447462) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 1368199) (lf 737304) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 14362034262) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843423) (lf 1130484879725854732) (lf 1843423) (lf 1843423)) (node (lf 3277145) (lf 7305676339897124077576) (lf 3277145) (lf 3277145))) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 125908377182403) (lf 963870384271835190) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 16845176854) (lf 16175177901) (lf 16175177901)) (node (lf 1105944) (lf 6125057704176870785044) (lf 1105944) (lf 1105944))) (node (node (lf 2886000675) (lf 125351037190184) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 8855473088855513284672) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 134702523875376) (lf 7986798679) (lf 7986798679)) (node (lf 14362001419) (lf 7010510435711887654948) (lf 14362001419) (lf 14362001419))) (node (node (lf 3020251173) (lf 94566456442924) (lf 3020251173) (lf 3020251173)) (node (lf 1108004270019068102) (lf 1026943867054456922) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277079) (lf 134705073422430) (lf 3277079) (lf 3277079)) (node (lf 117656804606038) (lf 891817192172601406) (lf 117656804606038) (lf 117656804606038))))) (node (node (node (node (lf 548899) (lf 1080987065200279648) (lf 8191327255104513048646) (lf 548899)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260715) (lf 7969660047360073564168) (lf 3260715) (lf 3260715))) (node (node (lf 24740957921293) (lf 1117009263874179096) (lf 24740957921293) (lf 24740957921293)) (node (lf 69823350956087) (lf 15033417824) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497435301) (lf 1103503963892465676) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359079) (lf 7969885227341442498568) (lf 3359079) (lf 3359079))) (node (node (lf 50029725442067) (lf 94565113888808) (lf 50029725442067) (lf 50029725442067)) (node (lf 127008023109831) (lf 1026926274868150330) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040902862) (lf 1103478676735262756) (lf 16040902862) (lf 16040902862)) (node (lf 100064618266664) (lf 999880488116797460) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 1026915284114751620) (lf 136347495776296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843405) (lf 8855401042256591503444) (lf 1843405) (lf 1843405)) (node (lf 2056429) (lf 138001998348358) (lf 2056429) (lf 2056429)) (node (lf 1138814) (lf 1071946878650482724) (lf 1138814) (lf 1138814)))) (node (node (node (lf 1597603) (lf 8456585227) (lf 1597603) (lf 1597603)) (node (lf 12886352044) (lf 117660629778496) (lf 12886352044) (lf 12886352044)) (node (lf 14832803997) (lf 1103463281693196296) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 1071931485487022088) (lf 3506497) (lf 3506497))) (node (node (lf 385041) (lf 1035953265466703896) (lf 385041) (lf 385041)) (node (lf 12953575609) (lf 864791188308705334) (lf 12953575609) (lf 12953575609)) (node (lf 131407143297191) (lf 1130507970007253012) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 7231790286609372577804) (lf 3408241) (lf 3408241))) (node (node (lf 10537312397) (lf 1032232) (lf 10537312397) (lf 10537312397)) (node (lf 58829979607107) (lf 8456454202) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130496976098770982) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 9329000488) (lf 972870983906312214) (lf 9329000488) (lf 9329000488))) (node (node (lf 22542605918217) (lf 136350985551916) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 1035944470984310868) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 138001460822078) (lf 3318163) (lf 3318163)) (node (lf 126453166161978) (lf 1071957877524906022) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 10000375941) (lf 954857684640038936) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 131955086458956) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269340878) (lf 1130512367248523272) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375437) (lf 8781388844198808289288) (lf 3375437) (lf 3375437))) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 8486367065097252634678) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642281) (lf 16443179030) (lf 66528037642281) (lf 66528037642281)) (node (lf 3219847) (lf 7453250294686092181516) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 1117004865827602472) (lf 14966841503) (lf 14966841503)) (node (lf 14832738507) (lf 954868682575216704) (lf 14832738507) (lf 14832738507)) (node (lf 9224480056518695862450) (lf 1130500274902138922) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 475147) (lf 118754235842582) (lf 475147) (lf 475147))) (node (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 1103500669518282826) (lf 3260685) (lf 3260685)) (node (lf 1080969472745799744) (lf 7969786166841337839658) (lf 1080969472745799744) (lf 1080969472745799744)))) (node (node (node (lf 79790579942186610048679940) (lf 868376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228341811) (lf 14362165334) (lf 4228341811) (lf 4228341811)) (node (lf 1859683) (lf 1103472078054785036) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 828759097586614280) (lf 3440987) (lf 3440987))) (node (node (lf 954848892909928580) (lf 7896026204447548293148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295801989) (lf 8412724203990356328502) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 1130496975293464602) (lf 1957999) (lf 1957999)) (node (lf 116557292929048) (lf 738671709728833556) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 12013838499) (lf 136347495645224) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 1080969472141819968) (lf 1695947) (lf 1695947)) (node (lf 16712130775) (lf 1103489672657010736) (lf 16712130775) (lf 16712130775)) (node (lf 15033491552) (lf 8781397866791225835556) (lf 15033491552) (lf 15033491552))) (node (node (lf 97318390292645) (lf 1035922479409578028) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 1035953265466703962) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522841) (lf 138004682096744) (lf 3522841) (lf 3522841)) (node (lf 117654858416139) (lf 104465953521726) (lf 117654858416139) (lf 117654858416139))))) (node (node (node (node (lf 1204357) (lf 1117018061242564708) (lf 8781650087062056714310) (lf 1204357)) (node (lf 4228243495) (lf 14227767354) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 738665108095549448) (lf 3211569) (lf 3211569))) (node (node (lf 80999653353768227677749252) (lf 117654858416152) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96114251527134608588390430) (lf 136354743648356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074083391570215076) (lf 1130534357749841932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309929) (lf 8191327221019652587528) (lf 3309929) (lf 3309929))) (node (node (lf 85232590831888008332066826) (lf 475176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277897) (lf 1035940071326974010) (lf 13356277897) (lf 13356277897)) (node (lf 1657386792662138928) (lf 1130507971080994852) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9328607272) (lf 747687700647411734) (lf 9328607272) (lf 9328607272))) (node (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429406412) (lf 8412724220483030745172) (lf 131956429406412) (lf 131956429406412)) (node (lf 1941725) (lf 138003206307928) (lf 1941725) (lf 1941725)) (node (lf 1008906381149601846) (lf 7305703377987562766374) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 1409359877) (lf 136348502573176) (lf 1409359877) (lf 1409359877)) (node (lf 16107700401) (lf 126456722931776) (lf 16107700401) (lf 16107700401)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342661) (lf 7305604282303086018568) (lf 3342661) (lf 3342661))) (node (node (lf 81605370723245044590002182) (lf 1080990361923141656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1597507) (lf 1026920777309962294) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 1130514567077117972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 8191020978444014092300) (lf 3359091) (lf 3359091))) (node (node (lf 990878240020267148) (lf 105557411708968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927853687049044106) (lf 126450951569466) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251)) (node (lf 9329164328) (lf 104465953177622) (lf 9329164328) (lf 9329164328))) (node (node (lf 57727112241161) (lf 7822239236948668891180) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544182333624451366932) (lf 1080980467258097748) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 134703328591940) (lf 3514795) (lf 3514795)) (node (lf 136348770959418) (lf 7453376409769309945894) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 13221666949) (lf 1116987273641295896) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 14227816532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926440472734) (lf 1130522262853320712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 7010510420318724866056) (lf 3391829) (lf 3391829))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 8855355989767643299894) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 138001863180310) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408255) (lf 855785093665898508) (lf 3408255) (lf 3408255))) (node (node (lf 15101075613) (lf 1035944469373550632) (lf 15101075613) (lf 15101075613)) (node (lf 15906480325) (lf 8855401031261475225664) (lf 15906480325) (lf 15906480325)) (node (lf 2023543) (lf 1130512369530224682) (lf 2023543) (lf 2023543)) (node (lf 12886040640) (lf 6493992588950267789338) (lf 12886040640) (lf 12886040640))) (node (node (lf 94569476931722) (lf 8265096202707324796972) (lf 94569476931722) (lf 94569476931722)) (node (lf 65426780905495) (lf 1026938371241181270) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 138002266128458) (lf 3244303) (lf 3244303)) (node (lf 105562176995392) (lf 999892582744703018) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 9740061028098951421958) (lf 1008906378532012056) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 34638576115755) (lf 15033172058) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 8191147077034557440008) (lf 3277151) (lf 3277151))) (node (node (lf 47832447000599) (lf 7896161312436369653788) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377182341) (lf 8855464076158700388406) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327)) (node (lf 131950455947288) (lf 8191102047635353419796) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 15235080355) (lf 1080987063388209192) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 8855392030659290234956) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 1103492971191943216) (lf 16577650871) (lf 16577650871)) (node (lf 15301959780) (lf 828759099465662500) (lf 15301959780) (lf 15301959780))) (node (node (lf 97318390243469) (lf 94566456573996) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348761) (lf 126452293746778) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293467) (lf 6124949611188743929864) (lf 3293467) (lf 3293467)) (node (lf 117656804900950) (lf 972886383511928902) (lf 117656804900950) (lf 117656804900950)))))) (node (node (node (node (node (lf 286725) (lf 136348770959450) (lf 111063023288394) (lf 286725)) (node (lf 1062946280693907620) (lf 116560447045686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 8190984947447971807240) (lf 3309863) (lf 3309863))) (node (node (lf 352267) (lf 105560230330392) (lf 352267) (lf 352267)) (node (lf 483357) (lf 16643981402) (lf 483357) (lf 483357)) (node (lf 1035953273856082082) (lf 1103486371706159116) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490145) (lf 999900281473581064) (lf 3490145) (lf 3490145))) (node (node (lf 84023517546408279781031942) (lf 1035913683316555804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736550504384708614) (lf 1035927978309894198) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110621361574202983892762670) (lf 1130522264061280282) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 10470088732) (lf 855785094202769428) (lf 10470088732) (lf 10470088732))) (node (node (lf 55528357437477) (lf 1117018059967332392) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040845519) (lf 963882478899740748) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 1130525564072607792) (lf 206716307161176) (lf 206716307161176)) (node (lf 1138794) (lf 792723701350400036) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1335431) (lf 1080990363735162982) (lf 1071978764487688286) (lf 1335431)) (node (lf 62125695672361) (lf 15435874362) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275482) (lf 9150666050922397696102) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522871) (lf 855758700152012808) (lf 3522871) (lf 3522871))) (node (node (lf 112711552966797) (lf 8456454168) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886466718) (lf 15436071014) (lf 12886466718) (lf 12886466718)) (node (lf 57731273252903) (lf 1130493676355878932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457387) (lf 5682263784414951669772) (lf 3457387) (lf 3457387))) (node (node (lf 86871821664394) (lf 737320) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613961) (lf 1035944469373550650) (lf 1613961) (lf 1613961)) (node (lf 16175194289) (lf 1130514568150859812) (lf 16175194289) (lf 16175194289)) (node (lf 117657073008680) (lf 90166933094422) (lf 117657073008680) (lf 117657073008680))) (node (node (lf 127005875298467) (lf 117659287601196) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 8486529211176512684116) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 1130511271360757822) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1116992772475125814) (lf 855785095410728998) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 4630618117) (lf 116553870016536) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451407) (lf 1103478674856214536) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 828752500516749320) (lf 3293511) (lf 3293511))) (node (node (lf 1695903) (lf 10469310492) (lf 1695903) (lf 1695903)) (node (lf 13624713411) (lf 100064014319670) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1130534358286712852) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408249) (lf 6272586616372495335436) (lf 3408249) (lf 3408249))) (node (node (lf 4228112407) (lf 131948912001064) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 131949851967546) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 1130522264866586662) (lf 2023603) (lf 2023603)) (node (lf 94565113888779) (lf 12348882966) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 10920940892388331929636) (lf 8855256905078282829868) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510330671253) (lf 1080981565830021206) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 1103500669249847366) (lf 3227913) (lf 3227913)) (node (lf 954868683179196480) (lf 8191327237512327004198) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 319495) (lf 13690830872) (lf 319495) (lf 319495)) (node (lf 136902151184567) (lf 131955623329876) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623114840) (lf 1103512759717183496) (lf 23623114840) (lf 23623114840)) (node (lf 3359063) (lf 747672311913824264) (lf 3359063) (lf 3359063))) (node (node (lf 83418980732527781374738436) (lf 126454307012636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15369543875) (lf 8486466144289054965814) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 138003205521430) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85770966892568) (lf 792714901499068436) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 134701583761450) (lf 8523800679) (lf 8523800679)) (node (lf 14228217940) (lf 6272640672762163413028) (lf 14228217940) (lf 14228217940))) (node (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 9150666042126304673878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 134704670769240) (lf 3162391) (lf 3162391)) (node (lf 1035944471588290644) (lf 8191327243009885143088) (lf 1035944471588290644) (lf 1035944471588290644))))) (node (node (node (node (lf 548875) (lf 1035951068658057312) (lf 1071978769453793374) (lf 548875)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 14564384981) (lf 1026943868799320160) (lf 14564384981) (lf 14564384981)) (node (lf 3162411) (lf 6493920521460625080328) (lf 3162411) (lf 3162411))) (node (node (lf 1400971) (lf 1026937269984591896) (lf 1400971) (lf 1400971)) (node (lf 1564735) (lf 15033253984) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 1103492968776024076) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424613) (lf 8191210127429340741640) (lf 3424613) (lf 3424613))) (node (node (lf 48929945329673) (lf 963864884028997672) (lf 48929945329673) (lf 48929945329673)) (node (lf 15503777987) (lf 1116992771602710582) (lf 15503777987) (lf 15503777987)) (node (lf 131957436235982) (lf 1130494776941264932) (lf 131957436235982) (lf 131957436235982)) (node (lf 94567328481320) (lf 7969885233938512265236) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 125355869642914) (lf 1117019159478976552) (lf 125355869642914) (lf 125355869642914)) (node (lf 1843407) (lf 8265105231896812109908) (lf 1843407) (lf 1843407)) (node (lf 136905708437688) (lf 134702926594110) (lf 136905708437688) (lf 136905708437688)) (node (lf 16644137080) (lf 101166076461092) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 1597579) (lf 126453166358630) (lf 1597579) (lf 1597579)) (node (lf 91882494649641645491191824) (lf 1032250) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101305037) (lf 1117024657439916144) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 972852292208476168) (lf 3277119) (lf 3277119))) (node (node (lf 918828892453707914) (lf 1080987063388209176) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362592305) (lf 136355548954736) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526567) (lf 1130500273425743892) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309935) (lf 6493920523659648335884) (lf 3309935) (lf 3309935))) (node (node (lf 10537361557) (lf 868392) (lf 10537361557) (lf 10537361557)) (node (lf 50032947060803) (lf 123151745499194) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 134701181108260) (lf 811091) (lf 811091)) (node (lf 125353654517800) (lf 999890383049900054) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 126456052375686) (lf 126455380754476) (lf 126456052375686) (lf 126456052375686)) (node (lf 14430134467) (lf 1035944469642133588) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 1130522266477199422) (lf 3252619) (lf 3252619)) (node (lf 125351036928007) (lf 972878685722574886) (lf 125351036928007) (lf 125351036928007)))) (node (node (node (lf 10000343173) (lf 125351036780568) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 1130507969201946632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260747) (lf 7969732104954111623176) (lf 3260747) (lf 3260747))) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 3288473609) (lf 3288473609)) (node (lf 14161600707) (lf 864791190053584950) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 138000118136854) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 6494001588452941152268) (lf 3506553) (lf 3506553))) (node (node (lf 1564831) (lf 1026926274868150312) (lf 1564831) (lf 1564831)) (node (lf 1495237412451287052) (lf 918839884214009920) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 1103512761730449446) (lf 1859795) (lf 1859795)) (node (lf 12214255627) (lf 972886377069330454) (lf 12214255627) (lf 12214255627))) (node (node (lf 58827831877675) (lf 94565114003500) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002017000365523092) (lf 8486511197877514797142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 138001997692998) (lf 3178765) (lf 3178765)) (node (lf 1026926277485690944) (lf 8781650069469870669862) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 1630343) (lf 15033171992) (lf 1630343) (lf 1630343)) (node (lf 16644513974) (lf 123159664394326) (lf 16644513974) (lf 16644513974)) (node (lf 15101305049) (lf 137998104707084) (lf 15101305049) (lf 15101305049)) (node (lf 3342681) (lf 7453250292487068925960) (lf 3342681) (lf 3342681))) (node (node (lf 954848892909928580) (lf 10470015004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14295867589) (lf 1008906378532306998) (lf 14295867589) (lf 14295867589)) (node (lf 15906676941) (lf 138004682096662) (lf 15906676941) (lf 15906676941)) (node (lf 1138712) (lf 6493992585651732906004) (lf 1138712) (lf 1138712))) (node (node (lf 3422904355) (lf 126450683035688) (lf 3422904355) (lf 3422904355)) (node (lf 6375989319) (lf 1035933475868033088) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 138001058758704) (lf 7986798647) (lf 7986798647)) (node (lf 14362435670) (lf 7305658340891777351716) (lf 14362435670) (lf 14362435670))) (node (node (lf 24741897609229) (lf 8486511174787770613804) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621101254) (lf 1035951066443415642) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293463) (lf 138003608305758) (lf 3293463) (lf 3293463)) (node (lf 1035945571099918422) (lf 909831590682116158) (lf 1035945571099918422) (lf 1035945571099918422))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015862219309152) (lf 972886378143219782) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 12214845494) (lf 3154468903) (lf 3154468903)) (node (lf 16711885015) (lf 1080987064327864416) (lf 16711885015) (lf 16711885015)) (node (lf 3309867) (lf 8191020976244990836744) (lf 3309867) (lf 3309867))) (node (node (lf 42333143965709) (lf 116556688949272) (lf 42333143965709) (lf 42333143965709)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 1130525561656688652) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408231) (lf 8191246156226359771144) (lf 3408231) (lf 3408231))) (node (node (lf 50031738724379) (lf 1116987273641295912) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489704943750) (lf 1035933474257109050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 1130500274499485732) (lf 1974385) (lf 1974385)) (node (lf 100064886702120) (lf 855768595756695574) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 125355869642884) (lf 8456585256) (lf 125355869642884) (lf 125355869642884)) (node (lf 1974477) (lf 9150548947436481200212) (lf 1974477) (lf 1974477)) (node (lf 2056413) (lf 134703731900490) (lf 2056413) (lf 2056413)) (node (lf 864791193073483830) (lf 828755801064947750) (lf 864791193073483830) (lf 864791193073483830)))) (node (node (node (lf 7158066364012550996100) (lf 9329164394) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281685164) (lf 12885639232) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832738461) (lf 1130484879457419272) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 6272586614173472079880) (lf 3547567) (lf 3547567))) (node (node (lf 385035) (lf 1080989262411497496) (lf 385035) (lf 385035)) (node (lf 12953575601) (lf 963870381587251254) (lf 12953575601) (lf 12953575601)) (node (lf 1108016365720846534) (lf 1103489670777962516) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441009) (lf 7305577262904345001996) (lf 3441009) (lf 3441009))) (node (node (lf 14832345237) (lf 100059450884136) (lf 14832345237) (lf 14832345237)) (node (lf 99739700883462732043010058) (lf 1035953265466703930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1130500274633703462) (lf 2023669) (lf 2023669)) (node (lf 131950724382760) (lf 999892582073188374) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 57727112241189) (lf 11543756844) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 1080980466318524500) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 1130534361105285182) (lf 3350935) (lf 3350935)) (node (lf 9060565050) (lf 7969849215037097885734) (lf 9060565050) (lf 9060565050)))) (node (node (node (lf 11074117765) (lf 963864884028997656) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 136353133035596) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926440472734) (lf 1103492968507588616) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 6272640657369000624136) (lf 3391821) (lf 3391821))) (node (node (lf 1812127763) (lf 10469457948) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 864791191127326774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960349040680) (lf 16845832214) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3416479) (lf 7969759128750899150860) (lf 3416479) (lf 3416479))) (node (node (lf 12953313437) (lf 963886874261880872) (lf 12953313437) (lf 12953313437)) (node (lf 15906480331) (lf 8265105220901695832128) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 138001058709546) (lf 2040053) (lf 2040053)) (node (lf 1138746) (lf 1071975465952673814) (lf 1138746) (lf 1138746))) (node (node (lf 90068884478223274941366282) (lf 8486421102795223040044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775720983) (lf 1008923972731666518) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 1130522267282505802) (lf 3293453) (lf 3293453)) (node (lf 1080969471201902603) (lf 855785095679164458) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 9739988966106397196292) (lf 16107044888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228341803) (lf 131955757547606) (lf 4228341803) (lf 4228341803)) (node (lf 6913040483) (lf 1130493675819008012) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 7010555456314998652936) (lf 3473755) (lf 3473755))) (node (node (lf 116558702747780) (lf 8264961085922410414108) (lf 116558702747780) (lf 116558702747780)) (node (lf 15369543813) (lf 8486511180285328752694) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 1130500273828397082) (lf 62129856929895) (lf 62129856929895)) (node (lf 117656804573208) (lf 6494001592850987663380) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 15235063971) (lf 8456454184) (lf 15235063971) (lf 15235063971)) (node (lf 1695943) (lf 1116998269160849472) (lf 1695943) (lf 1695943)) (node (lf 16712130743) (lf 1130511270421233712) (lf 16712130743) (lf 16712130743)) (node (lf 15033171979) (lf 6494019616045590200356) (lf 15033171979) (lf 15033171979))) (node (node (lf 97318390292621) (lf 8855473077860397006892) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 125352782102618) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 5460866824533992112136) (lf 3195163) (lf 3195163)) (node (lf 1080981567642140758) (lf 1071961177267748926) (lf 1080981567642140758) (lf 1080981567642140758))))) (node (node (node (node (lf 1335429) (lf 125352782102539) (lf 972888577166475338) (lf 1335429)) (node (lf 7449468967) (lf 14362001466) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1035953267077333092) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 747672307484508168) (lf 3244337) (lf 3244337))) (node (node (lf 81000833945388945089052676) (lf 1080981565829988376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96114251522628260181950494) (lf 15301853284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099008066820014244) (lf 134700106694676) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342697) (lf 972852293282758664) (lf 3342697) (lf 3342697))) (node (node (lf 85232590957989897477251082) (lf 12885426216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1777863) (lf 112157300195386) (lf 1777863) (lf 1777863)) (node (lf 202317723713584) (lf 1103489671851704356) (lf 202317723713584) (lf 202317723713584)) (node (lf 105562176487464) (lf 765702099425329174) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 88859811084653856798556166) (lf 11543199788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 137455329968348) (lf 138003608961118) (lf 137455329968348) (lf 137455329968348)) (node (lf 1035927978913873974) (lf 7969786164642314584102) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 2483101701) (lf 136348771008632) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 12885770304) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001999) (lf 1103472077786349576) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162439) (lf 7453178234893030866952) (lf 3162439) (lf 3162439))) (node (node (lf 1302667) (lf 126452293746712) (lf 1302667) (lf 1302667)) (node (lf 4765294659) (lf 1035927976698921014) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 1103500665894404116) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391859) (lf 666609717644263436) (lf 3391859) (lf 3391859))) (node (node (lf 1302559) (lf 6040272936) (lf 1302559) (lf 1302559)) (node (lf 927853687049044106) (lf 1080990361923141690) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 1103489671985922086) (lf 2007219) (lf 2007219)) (node (lf 11543085067) (lf 108863999754262) (lf 11543085067) (lf 11543085067))) (node (node (lf 26940786647049) (lf 819749696221659180) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510599237843) (lf 1008923970718351446) (lf 121510599237843) (lf 121510599237843)) (node (lf 3547567) (lf 1103512763743715396) (lf 3547567) (lf 3547567)) (node (lf 9060728890) (lf 7969885243834116915238) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 13221798021) (lf 94566456066072) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287311026) (lf 123159530176596) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122609909481630) (lf 1103503963624030216) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424597) (lf 7305658325498614562824) (lf 3424597) (lf 3424597))) (node (node (lf 14161240211) (lf 117658213859356) (lf 14161240211) (lf 14161240211)) (node (lf 11953868503918561476612) (lf 8486457137089800208438) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098570) (lf 134703462531094) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441023) (lf 101164465848332) (lf 3441023) (lf 3441023))) (node (node (lf 12886196380) (lf 1080980466318344232) (lf 12886196380) (lf 12886196380)) (node (lf 13758931085) (lf 105560230543424) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 1130514568553513002) (lf 8523817079) (lf 8523817079)) (node (lf 13690830859) (lf 828753601236353050) (lf 13690830859) (lf 13690830859))) (node (node (lf 11544125578) (lf 8486457131592242069548) (lf 11544125578) (lf 11544125578)) (node (lf 103367511432038939215151126) (lf 9150621006130030886998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 1103512764146368586) (lf 3260687) (lf 3260687)) (node (lf 112157300195339) (lf 855785096081817648) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 9195012228) (lf 6040272920) (lf 9195012228) (lf 9195012228)) (node (lf 34638576050203) (lf 15301640282) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1103478675124649996) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 792708308187611144) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 954848888949997596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172895966150788) (lf 1026920779055136822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 1103489671180615706) (lf 69826438324303) (lf 69826438324303)) (node (lf 136348502523928) (lf 747678908983590932) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 12013887651) (lf 1117015860944044072) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 9150539935839179931724) (lf 14966972619) (lf 14966972619)) (node (lf 1117028512710705334) (lf 1130514568956166192) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 15436144742) (lf 7010555471708161441828) (lf 15436144742) (lf 15436144742))) (node (node (lf 130304007577765) (lf 1080958477025542188) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882073) (lf 131948912394330) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 6493884492663606050824) (lf 3162407) (lf 3162407)) (node (lf 126452897726554) (lf 999907981276201030) (lf 126452897726554) (lf 126452897726554)))))) (node (node (node (node (node (lf 548869) (lf 9060728922) (lf 999917876880851032) (lf 548869)) (node (lf 1062946280693907596) (lf 117659958689846) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691792317210438565912) (lf 1026943867457142880) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326247) (lf 630578721601978376) (lf 3326247) (lf 3326247))) (node (node (lf 614411) (lf 1080969471201902616) (lf 614411) (lf 614411)) (node (lf 532525) (lf 1032282) (lf 532525) (lf 532525)) (node (lf 1876069) (lf 1130507969470382092) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 101164197412872) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 11543085096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504854511622) (lf 1080963973644107830) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507192058063) (lf 1130525562596212762) (lf 132507192058063) (lf 132507192058063)) (node (lf 10470121500) (lf 972878684514615316) (lf 10470121500) (lf 10470121500))) (node (node (lf 125905692565667) (lf 125352782102568) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695949) (lf 9150593979034708475980) (lf 1695949) (lf 1695949)) (node (lf 206716307046488) (lf 134701986414640) (lf 206716307046488) (lf 206716307046488)) (node (lf 16107266160) (lf 855785095276511268) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1597575) (lf 1117019160754192486) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 868410) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224209946) (lf 1117019159881777254) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391803) (lf 882780298318888968) (lf 3391803) (lf 3391803))) (node (node (lf 774704907278172292) (lf 1026943867054456856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105565935550622) (lf 16107044970) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 1130494775867523092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506539) (lf 6051198665889813790732) (lf 3506539) (lf 3506539))) (node (node (lf 1286173) (lf 15033172008) (lf 1286173) (lf 1286173)) (node (lf 1777801) (lf 117653784674362) (lf 1777801) (lf 1777801)) (node (lf 132507124990128) (lf 1103500666968145956) (lf 132507124990128) (lf 132507124990128)) (node (lf 9328869416) (lf 792724797103849494) (lf 9328869416) (lf 9328869416))) (node (node (lf 100066766635142) (lf 11543461932) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430150867) (lf 1026937270387376212) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 1130512370872401982) (lf 3187075) (lf 3187075)) (node (lf 100064618856502) (lf 882806693175001126) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 4630683653) (lf 117653515862040) (lf 4630683653) (lf 4630683653)) (node (lf 100067571941522) (lf 117661435084876) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451359) (lf 1130500272620437512) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342663) (lf 7010501413119470108680) (lf 3342663) (lf 3342663))) (node (node (lf 113260301992070) (lf 1116978477548240924) (lf 113260301992070) (lf 113260301992070)) (node (lf 14161584323) (lf 7527136373262611120182) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 137999044263958) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424633) (lf 6493992581253686394892) (lf 3424633) (lf 3424633))) (node (node (lf 6375596055) (lf 8456192040) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 136347898544186) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419)) (node (lf 94567328989228) (lf 891817184522125334) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 10920940888539839889416) (lf 819749698637578284) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 9003002018649834406084) (lf 1117010363385856086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 1103503967784779846) (lf 3260681) (lf 3260681)) (node (lf 963875882433953856) (lf 972868785957175334) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 581639) (lf 14227767320) (lf 581639) (lf 581639)) (node (lf 12886417590) (lf 136353669906516) (lf 12886417590) (lf 12886417590)) (node (lf 15101321433) (lf 1130534357481406472) (lf 15101321433) (lf 15101321433)) (node (lf 3424599) (lf 8781397851398063046664) (lf 3424599) (lf 3424599))) (node (node (lf 117108525670547) (lf 10469851164) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289283) (lf 8855401025763917086774) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 138003608223766) (lf 16175177957) (lf 16175177957)) (node (lf 9060024344) (lf 101165002047508) (lf 9060024344) (lf 9060024344))) (node (node (lf 2617548835) (lf 117656200593448) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 1026926276613275712) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 138000118644778) (lf 8523800663) (lf 8523800663)) (node (lf 14362001415) (lf 6494001601647080685604) (lf 14362001415) (lf 14362001415))) (node (node (lf 3288703019) (lf 9150548925446248644652) (lf 3288703019) (lf 3288703019)) (node (lf 999917878962176198) (lf 1080981566769725526) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211543) (lf 1103512765085892696) (lf 3211543) (lf 3211543)) (node (lf 116555346771979) (lf 972874283515314224) (lf 116555346771979) (lf 116555346771979))))) (node (node (node (node (lf 286739) (lf 1035951068926492768) (lf 130854232637544) (lf 286739)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043093) (lf 1035951068054077536) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195179) (lf 828743704423596040) (lf 3195179) (lf 3195179))) (node (node (lf 1663115) (lf 1035944469373550616) (lf 1663115) (lf 1663115)) (node (lf 35738356244535) (lf 131956428636256) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 1130514566540247052) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 8781505937789120135176) (lf 3457381) (lf 3457381))) (node (node (lf 1261056275853262868) (lf 94564040146984) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503843527) (lf 963875879145439290) (lf 15503843527) (lf 15503843527)) (node (lf 16108085454) (lf 1103475378200330276) (lf 16108085454) (lf 16108085454)) (node (lf 1105960) (lf 8191327227616722354196) (lf 1105960) (lf 1105960))) (node (node (lf 1026915284114751620) (lf 126452293746728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1974479) (lf 8412679184486756958292) (lf 1974479) (lf 1974479)) (node (lf 1121531563521802424) (lf 138001461477438) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1106046) (lf 8191327236412815376420) (lf 1106046) (lf 1106046)))) (node (node (node (lf 1335443) (lf 131950724382826) (lf 1335443) (lf 1335443)) (node (lf 91882494649641645491159056) (lf 112163071557696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101304989) (lf 1103458883646619656) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 999873890375352328) (lf 3309887) (lf 3309887))) (node (node (lf 7527046286980775231620) (lf 1117015860944044056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 175926223028272) (lf 16107159664) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 134702523645972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 828743704692031500) (lf 3342703) (lf 3342703))) (node (node (lf 10537361549) (lf 16107044904) (lf 10537361549) (lf 10537361549)) (node (lf 58829979623499) (lf 126450683035706) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 1103512761596231716) (lf 811059) (lf 811059)) (node (lf 126452897726504) (lf 91266444738582) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 1035927981061849222) (lf 11543593004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134419) (lf 8855473099850629562452) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675)) (node (lf 125351036928011) (lf 999900283486847014) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 11074084997) (lf 126450682626072) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 126457528238156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 1103489669972656136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293515) (lf 8191093033839028895752) (lf 3293515) (lf 3293515))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 8265006136212335362102) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227497) (lf 134701985955862) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539321) (lf 828753600296828940) (lf 3539321) (lf 3539321))) (node (node (lf 1826975) (lf 105561572507688) (lf 1826975) (lf 1826975)) (node (lf 182524098150412) (lf 8855355995265201438784) (lf 182524098150412) (lf 182524098150412)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763)) (node (lf 12214951990) (lf 111057654333462) (lf 12214951990) (lf 12214951990))) (node (node (lf 58827831894059) (lf 1080958476085575724) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834291348) (lf 1008923971389489238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 1103512763877933126) (lf 3195149) (lf 3195149)) (node (lf 1035933476472012864) (lf 1071947978162110502) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 1122313) (lf 15301640216) (lf 1122313) (lf 1122313)) (node (lf 136352328261814) (lf 125358687682646) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 1103466580496564236) (lf 1843421) (lf 1843421)) (node (lf 3359067) (lf 7969759126551875895304) (lf 3359067) (lf 3359067))) (node (node (lf 116558702747794) (lf 7084369465202851627036) (lf 116558702747794) (lf 116558702747794)) (node (lf 15369609413) (lf 1080963973643976758) (lf 15369609413) (lf 15369609413)) (node (lf 15906676909) (lf 1130493676758532122) (lf 15906676909) (lf 15906676909)) (node (lf 100064618266648) (lf 7305649324896429572116) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 11208532131) (lf 7114276904) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 1080969471202246720) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1103486374122078256) (lf 7986667575) (lf 7986667575)) (node (lf 737291) (lf 7969741127546529169444) (lf 737291) (lf 737291))) (node (node (lf 3288703013) (lf 9150593961442522431532) (lf 3288703013) (lf 3288703013)) (node (lf 1108007568553951430) (lf 1080987063388209242) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326231) (lf 1130534363252768862) (lf 3326231) (lf 3326231)) (node (lf 1035945568885194763) (lf 972881985465417790) (lf 1035945568885194763) (lf 1035945568885194763))))) (node (node (node (node (lf 1106053) (lf 123154363039840) (lf 8781623065464292442182) (lf 1106053)) (node (lf 4228243499) (lf 12885426234) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 1117015861346893920) (lf 15101272277) (lf 15101272277)) (node (lf 3326251) (lf 666607518621007880) (lf 3326251) (lf 3326251))) (node (node (lf 42333143932933) (lf 1008923970718318616) (lf 42333143932933) (lf 42333143932933)) (node (lf 96111964126363120197550110) (lf 15301689444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260004) (lf 134699570495500) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424615) (lf 8781541966586139164680) (lf 3424615) (lf 3424615))) (node (node (lf 50031738740763) (lf 94566456066088) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630405) (lf 1116998268757737530) (lf 1630405) (lf 1630405)) (node (lf 62129856913457) (lf 134702523777060) (lf 62129856913457) (lf 62129856913457)) (node (lf 3892641799) (lf 972862187813158934) (lf 3892641799) (lf 3892641799))) (node (node (lf 1368103) (lf 1117024657037197352) (lf 1368103) (lf 1368103)) (node (lf 16175079629) (lf 963886876946251860) (lf 16175079629) (lf 16175079629)) (node (lf 2007277) (lf 138002266783818) (lf 2007277) (lf 2007277)) (node (lf 954863185621057590) (lf 765703203097755686) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 1089541) (lf 1117024658312331376) (lf 1089541) (lf 1089541)) (node (lf 16107577516) (lf 123158187999296) (lf 16107577516) (lf 16107577516)) (node (lf 1826911) (lf 134699301388296) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 6493947543058389352456) (lf 3178821) (lf 3178821))) (node (node (lf 647199) (lf 1117018059967332376) (lf 647199) (lf 647199)) (node (lf 12953526449) (lf 100061598400566) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365720846502) (lf 1103490770289606676) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457393) (lf 7453151215494289850380) (lf 3457393) (lf 3457393))) (node (node (lf 14832345229) (lf 864791188308672552) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233317385855918090) (lf 1080989262411497530) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 134702523793446) (lf 2056437) (lf 2056437)) (node (lf 136348502523944) (lf 972874282441244694) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 26940786663433) (lf 819749694074175532) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 116556689129556) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3449251) (lf 1103500669115629636) (lf 3449251) (lf 3449251)) (node (lf 9329000506) (lf 855775195645329446) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 13221601413) (lf 94564040146968) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 13691240524) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269340830) (lf 1130514566271811592) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457357) (lf 6494001586253917896712) (lf 3457357) (lf 3457357))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 138001460477974) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359103) (lf 7969786150348663422988) (lf 3359103) (lf 3359103))) (node (node (lf 15100797085) (lf 1008922871206674472) (lf 15100797085) (lf 15100797085)) (node (lf 13758980237) (lf 8486466149786613104704) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 1130507971483648042) (lf 2007269) (lf 2007269)) (node (lf 12886007872) (lf 122052770775062) (lf 12886007872) (lf 12886007872))) (node (node (lf 90068884532267570048622602) (lf 918828890439909420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48934106488855) (lf 1026938369899003990) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383)) (node (lf 1116998269764829248) (lf 101166479114282) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 9740061023700435124228) (lf 16643981336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228341787) (lf 136353804124246) (lf 4228341787) (lf 4228341787)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 7305703361494888349704) (lf 3490139) (lf 3490139))) (node (node (lf 30238247673875) (lf 8412535038512355262492) (lf 30238247673875) (lf 30238247673875)) (node (lf 125908377247941) (lf 8855446061760190873654) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 134702523695130) (lf 69826572574827) (lf 69826572574827)) (node (lf 126452897726488) (lf 828753600833699860) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 11476983971) (lf 1026943867054456872) (lf 11476983971) (lf 11476983971)) (node (lf 1827023) (lf 7896161338824648720460) (lf 1827023) (lf 1827023)) (node (lf 16577781975) (lf 1103490772168654896) (lf 16577781975) (lf 16577781975)) (node (lf 15033524320) (lf 7010528450110397169700) (lf 15033524320) (lf 15033524320))) (node (node (lf 95119232770189) (lf 1035922480751755308) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603545) (lf 126450951569498) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 630578716099051528) (lf 3244315) (lf 3244315)) (node (lf 1117010364392734806) (lf 972885284000301124) (lf 1117010364392734806) (lf 1117010364392734806))))) (node (node (node (node (lf 1597573) (lf 125353654730852) (lf 999910174930747466) (lf 1597573)) (node (lf 7449600047) (lf 737338) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454570708) (lf 125352782151780) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 765686706262425608) (lf 3309873) (lf 3309873))) (node (node (lf 81000834017446539126980612) (lf 1117010363385823256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691372703) (lf 15435907174) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 137998641578004) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 999873891047030792) (lf 3359083) (lf 3359083))) (node (node (lf 85232590957989897410068490) (lf 13690830888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630345) (lf 963886874261880890) (lf 1630345) (lf 1630345)) (node (lf 202317723664432) (lf 1103490771363348516) (lf 202317723664432) (lf 202317723664432)) (node (lf 105562444922920) (lf 792723697592205334) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 88859811120682653817520134) (lf 105564659515436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 16443179112) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035927979182309430) (lf 8191147093527231856678) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 4630585349) (lf 10469212184) (lf 4630585349) (lf 4630585349)) (node (lf 3691405347) (lf 131954281152576) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 8191047997842755108872) (lf 3211591) (lf 3211591))) (node (node (lf 1695883) (lf 8456585240) (lf 1695883) (lf 1695883)) (node (lf 5033730115) (lf 100062672142390) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1130525562193559572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 8781316788803793485836) (lf 3424627) (lf 3424627))) (node (node (lf 2080595991) (lf 125351036928040) (lf 2080595991) (lf 2080595991)) (node (lf 113263389532298) (lf 126452293746746) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056439) (lf 1103490771497566246) (lf 2056439) (lf 2056439)) (node (lf 11543863340) (lf 111063023042582) (lf 11543863340) (lf 11543863340))) (node (node (lf 57727649128485) (lf 8264961094718503436332) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311307530389) (lf 1026938369496268886) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 1130534361507938372) (lf 3383707) (lf 3383707)) (node (lf 8456192011) (lf 8191246172719034187814) (lf 8456192011) (lf 8456192011)))) (node (node (node (lf 7231862348606289805445) (lf 12214255640) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1107986675685277862) (lf 125358553464916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 7453232278088559411208) (lf 3473749) (lf 3473749))) (node (node (lf 945853788618653843) (lf 10469720092) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11953940561512599404548) (lf 8855392018564662329398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545429098538) (lf 138001997414422) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473791) (lf 972854492306014220) (lf 3473791) (lf 3473791))) (node (node (lf 15033680028) (lf 1117009263874179112) (lf 15033680028) (lf 15033680028)) (node (lf 14832738445) (lf 105561572720704) (lf 14832738445) (lf 14832738445)) (node (lf 8121147495) (lf 1103500667370799146) (lf 8121147495) (lf 8121147495)) (node (lf 13691347020) (lf 999900282681540634) (lf 13691347020) (lf 13691347020))) (node (node (lf 94569476931722) (lf 9150539918246993887276) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441748167) (lf 1035945570495938646) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 1130534361910591562) (lf 3293455) (lf 3293455)) (node (lf 1117004867103031372) (lf 891813893100847152) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 1138699) (lf 123151745237016) (lf 1138699) (lf 1138699)) (node (lf 11584834533905444192282) (lf 15435874394) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789603) (lf 1130500272888872972) (lf 15369789603) (lf 15369789603)) (node (lf 3375457) (lf 855785093397463048) (lf 3375457) (lf 3375457))) (node (node (lf 84023517438318590189256710) (lf 963856088204754972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630279) (lf 1035927976967716918) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 1130511268944838682) (lf 69826438324271) (lf 69826438324271)) (node (lf 9060728856) (lf 7969759133148945661972) (lf 9060728856) (lf 9060728856))) (node (node (lf 15235113123) (lf 123153758814248) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 954875279644983372) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1103500667773452336) (lf 2039929) (lf 2039929)) (node (lf 15435874315) (lf 7305703376888051138596) (lf 15435874315) (lf 15435874315))) (node (node (lf 130304007577741) (lf 12214288438) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 8456585306) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7010393326728413020168) (lf 3211559) (lf 3211559)) (node (lf 126453166162010) (lf 108864000032838) (lf 126453166162010) (lf 126453166162010)))))))
set_option maxRecDepth 524288 in
private def p31148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c8a9516386d60dbc8b0cd4320da35028afc06301764484082515d87a20f6422e8d46a2b711c40b05159819a032c8698c30991703141544b6b811e41b419f835719152da65b48b6b09f22dc28abc3d5178531d60f28c74a2ab00ec03951538a9614fc0a690e504be0aa28a8cd43094e370a8a7c6d30b9d430e861822aa1af33c468184a720da3402344c53321ae1a228a6c055014d452e2ff91498da6183a88fd11f0c01451e032912ea28b13dc5fd50699a86315c89780cd20d1450e2eb86d10b99450659f84f7167544fe2ca804b009a04ea869c37321a518361b5836f1b8516d632380bb0b6a17822d9c5fd0c0a169c2d985c10c8a183289ec5db017544ee05d85d70bb6169c2d685c10c8218363068076a27302ec18185db226f1b0432051358c0a19f4322513380ca019c6a0513182ca0782897c16b0339434e04490d2a25b0b041ec8308a257429401781e0a2530dac1b791279afa41b46bc5123810a07a40658008922341b46e44747922243cc86a90e50e8e3552886c0cf01aa438c6794c839a0241b46814747a246368c48890e521e6053415282a904921d1c6414d9380e6000c07e422d845a02ea3a3ccd503d20864042806b221a04fc06a8063019607a410c80850e8e031c1b280bb0bb616b42f4810506ee0dd46ce83d91b251d1e047874709b6365a886c2ab00d633e485290e7003600bc093807d031634640658043221a449604d82290b9e186e369861aa24743946b64b73811e2dbe1b980c6922305344884b6b96e62dbc27d8b6aa24317a488fc6c10bb5447688e8c4a922324440b7808900d6031c0d490fb8a8e14fc87d511d83863682116c5df045a446e2d9861ea22f443c6838147198d443e09f814319cd183600383028013084c11490c50c32002403180670b4e333466f860d20da075426d8ce0a0bf020c0428cf292230224885806b1b46164c2a58549040a24440a682a505520aac12a80c721fa443c85e80df222e355466a8d6d19f2086409f905ea23313ec4d6505f81060d9404485490a8e018c86280cd1896012c1b983750156417c1ae82d4a22f35b488b8d18a17b022409990bca22f07946aa51118da21792887c2a904aa4444025910ea22b01ac03e50bfa17e1702889c3d90209244600e8911029a44422fcc6ab0bf1444603582a904aa01f4887cd19221b35b40de8c4a93130aa412a8cd49223164c044910b040a368c8868255034a24444c489131aa9262600e80891312265427c8991072a02aa489c1cd128e13ec4a049119226245c27d8910a21b0534154510b82ee0782884c49f0611441e1588255054544160259054a207083c03280bb218a176c15585ad05461804124819aa1bb43742fe5101a18a42ec0ca50ff827e03f287ec12f21cd43ee18784b4a1f31b442fe50f7a1d243ca87ac6d30be943ce2c98207041643be04690eea1e3082c877c17103c143b6368863ca1d71b4c2ec50e9829a0ad41524da3a1ca368a873c08b024142de2a5853f00d6097c85b50e5829a0acc15250e382a24292870c5eb0d56180a86fc0fd00e6179486ec6d10b81178e36985e2a1b7095415450d9863e0f9286bc6d90d75435604681dca1a70d5c19f50d18b661812867d06d07dd4336025807ca1971b6c350c6d50d41432630280bb0b66177a0cad04d1bdd06360c6801d0329431e0b5819aa18b08a4861c0bb2183186485fc6d10bad42f602980a6a1770db41b490b99ba241b46ef50b781820aa285ad0b11a6142ce03590b182de069a35bc06b02de06a22dcc5b90d6d42be2c985470a6e013c028849aa15b15742d190aba06e1602854c01f0066062a853c5950a9214dc17883c6a14b022c09250a3862e0faa81dc55d2075428606282a4a13f15641768431078d16f62de8624a13b05e40bd8552a137155420d858aa1330ee484bc6610b0a16ee2dd86cc8b7f16fc36b50958aba16922dfc5bf0d861612849c5750aaa09942c750918aba16120bac1750069423e231839f0d0619741dc508d8ad21692310c6d90c41422e23090898cb61b54340508787420ee2128c0fb04a11afe2b98555082a162a337c6bf0a651976364865c8be316ec2f846598cb21b6433750858aaa162a2dbc5b70c460942332c6d90cc9420e0178031090942062b783fb07bb03ec1ee507f8a8e14e4824507d8b42146436b86d90d6141ee2c0907988c241de36386c90d0541d62ab84950b360f1a839c39f076d076e046817103b541c6215816302be053415c506f81b203aa19dc2cb067541b6047837b05960d0a835c0eb005e0642000c0050002083c0ce90698456419e2fe86d10c314196062815ea0c7190c830c6ab0bd5417e05f80c3006905d60b981750aa541762b98452a0b701b42c585710ae60c5282cc385018d415e0a78454a0ab01a403e4591883a1642829c5550b210fb615b823a8677023c1bd833a87cf0fb42a183e6a0a311bc2ce504f98ae108462f504b862e0f9a22bc08f058a412a229c457018a114a826c14f08d60ddc22c504b86a20dcc19d5049886a1672823c32f09c141162c1848d20871b14345c6d50d154106216859ca07f0cbc214503d871a031a81dc5832073168c81bc6c3206b1b6436b50338ac20ff42c250318a9a150c0d384baa05f40bc5cf83f517a140be1fc83ff172540b62b18584a0570ea41d58034a05310e4813c3a50845) (ReplayFast.packedGroup 6 0x10842218d43219e2c3a90dd1531a76085c06288831a9e143c28a814f1a8e45840aa921b1a6a0adc69c521b829633c4041813d017a0184066822d03c607a40f291f798ee45346864883829e351c8a98d3b0a9614fc131814b19e215242cf91f71a6609f45628b330842220c6a180fb20da0fbc59551f7829e351c8a98d3b0b3e087c8b0814b19e2020c09e80c5017a01840f081dd006605c40f183431a1a350c2108b5f1a720adc69a80cd23ed01ee030807aa43306dc90bc1bb1b11485621c843f1149484e02c80eaa42309f414b520f8b8a18728d0c0bd02ca05ac8d0520d9ad2473c698520b8a26362a904c06100e9481e6e19205872a0cfa901d0d31ab9480610b820d1ae147fe8d78db4a3fb03141b3836b1b9237bc8fdc4b30a2547e626d8dd6a3ef06f48625095807200ec63b9095194d47d610f8d68a21347448588d10835f031406080bd1b5241b41a18da700660aec1ec9109035d42c606090b0a16b092406090b4a3e7127c0d450df827a167c281829b0a2a0aac11d4d9380c2364c33e86050336003c00290de9b2701842e485ed1b2547c61b890baa23f447c0d051ef95e20a4455b51ed81760a6c2ee91eb8d5618b28f4c1bb1b65479e0fa8c6ca3cb0da41b68ce120da337a8f1cd71049a3342875c015017643ac2d451e18bbe074c30ac67d0c2943be68a90ef1aa5477e8ef8d0aa39f05c48e751df84fa35a28eec3431af9475e0a0808323ad476e0c891d982e2081a323c6310c8d07d604481f503b9475e14b81190c5e19f42fd5143a28602ea8eac05503ee05c40c551d39aa609f46b851d1811a442a8e7c08d03e6077a8b5c05922d547362bf826ca393018406491c8a397041c65851c9813601d48e3c5c50ba1470606a80fca34b09f40e9519d84e209728cdc3a50872109287dc439181932960a590a5004600bc045854b0a7e43a46528262a1c70e841db4b59810a074a090c6250a0a04845ac90e321f5182e8d381c5838a182c36550fb8116152c29f85930296429487e802321ee0974131910b040e0adc652c23b018e06a4650c50721f52d6609085050116052c85290fd005e2ca2090c50516b23284664808b029604840968ca5020e21ca650c5050c4a32840c590e38a9614fc017816f21c6098a650c08b0036052c0924b5996b22dc61418a2696b314140458183029643f4852802f135e2ca62c981e1041122161408b708c4f1b543134505a34a3284282917f187514162828cf5125a070c6844505a34a32848bf8c3b0a0a467428286250a9614fc15b825c8a0b24b48e090e9110a01c467d8061233608cc0f1915b198e051429f8549017a053c8858d0719e6417c10b85051a020fbc1ec8b5916520a445f1450580d61894124906d1a060da405d85d90bb6177c36986c10cfa183c32485e90d5a07540b28013001e06a419c8105093e12cc22185051a1522164428cfaa38b18542eac67d0ba9470e0fd8232a38314dc29f858b04e233e28dfc08903f645328dbd0e919e946968d291b719dd46f6027807c910b22fc4408291110946ee03491b9a27e01f28d2d1a50c4a24b45138aab147a33e41488cfb04aa33c40da8d08a34b18944968cf904ca2aa48db91a51a1146de8dc8c3b236e41528dcc873020e331a8dbc0e10b2a14dc2a4805d00aa0f3409d887314c6038c47345b18c2a005433e85b0a36b339c2cf8cec8c171ae430550bfa17e01d2312ca11144e189414a8aaaa3670b0418051b186f246be292850ea35b0c441f750998742100c84c45bb8b7619828d5c1bd19dd189651386251421469e2ae85828c4b0a0451e8625234e363a8d4c14d21d2438c87e802f003643cc0c551a78552054467c46258566189467d91a7056e35c28d3c08b0b2608840a5812521fa00bc00d818b03c2081a312c2810c4a28f2371c6db0ce31b543384625955615a411e892d0c4a093c37181b9036a346468d82b11a291b8e68491911b65189654085690c4a18d437185a5050a10ec473815b1519469629b85470b26134424b8a96a34741dc2c246c78d921b1a32dc6d50cb546860f08d56a33f0194863819b226233ca8cdccf119f6152c29f8cc704c609348cd8abea33b0ac467c519ba3360a3c14a8b70a3372c241488ad4a33308bc28a8508a32f159c21f85a4a32b36a41b58db4a327022c0ee519182a20aa28c7c03f00ed46362619044a12b022c06b813102451b5e36c86d7212924364868906a31733cc26d8d02921b0884486874721ca34e40d881b71a32312c8c4c04f20a9413e8278c3a921b053429f854b05524394486825e888f045c2238d06921b053487290b7121a461e1bc8512921b12cc826890d223a0de4063918580324152486c90f122e14fc2a483ef121a110c6ce518386f2031a8c0c20d041e34ca889c38508b144360318d631ab644340a39112a2ff013482a516186da0da48b0517d837a34328bdc0d721c545ae0b7818a98eb45ac63a8c7aa2f30dcc1a1510388ba1164489c46707d516b66ae906d1ab5169e03282130176176c2d686010bae169c30c816b225e431c881849f0492244c1518995055613e41175177a09a375a8bac065218e06842538d5aa2e71b043005171999a32a4621916f820e03f28b6c0cd019630c261fc1b1036e30fa8b5c1f103d234422e2c6c10b8945a662b906d18a5455603281b722a9459e26d8d42a2cb)) (q (ReplayFast.packedGroup 6 0x8b48e887471aaa42d4004829b86d64402004c14f045a1d1c8e88d55219242d40a5905f027a018405d85d70bba1b4435586190c5a00242cf8ab51ac609f414b8249216245346954009829608b48e8905f0e8e355409e806101761774355862d21920a640048ccd04fa331a004c14b045a474482f87471aaa04f403080bb0bba1aac31690c90536092414c85d70da218642e090b50b26002488490b1007a06f4102822900e631d408390bd195100260a5822d23a2417c09e827d0242073485891ab001142d60a5822d23a2417c09e80611ad2477c0a78def217602ec2eb85dd0da21aac30c862d052e42d48a6c1bd03ca08a2864c061029608b43a391d11aaa0ab4864510186e24402891c1e513a144061b7814f1221433e8368dd6a193474482f813d029e33ec6d78d1119ae02ec06a85d90da617d40d7842123dd06be09e8d110176176c36086411b5206bc83682491b4e0f648af460d8c1a37441b38ddea183175c05d4d8fa1a636a26aad2010422355a68ccd190175320e1b4836d19053466860822e9a230da41b68da919b741b46d34b6996d2087410f8d3a96d3353c10d8db49633434c64d49119222375a576c4211af92ae605d8ab38bae1b442e0807692970c746b048f984ee2cca2eacd571aba167c2108bfa8893136c598422d829e08b40a5813d017a01846638ccb19ce020c22491e50baa33340f08171199206cc47c8ced043a252c31e80cd0192479c668494b894633aa47cc22d0296331c0a78ce7017a03142ea8ccd03c2332c0b88cc9036647942248083027a0184289850f093e24d431e820f11f118f6864819c8bab08b40a78ce723ca332c224814b198e020c09e80c500c2085431e8ced0a26143c24f85d5033a181433e85df017624d606688f98a4a334231ec22d199608540a78ce723ca052c663863d19c21084477c4db04f22cc231ec4490296331c041813d018a02f4030906d067e0d0c66f83450062007c15d82c5094e336c01f83030c7a18fc32086d10da61b0431b85a90bb60b7400a80bb0762034c0648c9f18da04cc07645d5837633aa224c0bd02ca05ac0f08ccc845b152c29f822d11f2252c146824d04c62c645b48935089203240a7824d0baa0354126821b018a02f40308ab904fa05640d0819b093e05940b3851303c243bc6888d6918f6167c8df815515b1056609e86050c0219f436085ed0c56041414d843f08862c440ac8aec8893093458c8b6901aa020c10d813d00c2053c2ea88ef02ce066c30286010cfa1b042ef85ed0c5602ec0828449053517566ce8d85056e2c442ea8ab2926b08b447c894b049a152c29f828d04c62c645b4821b00c2033468c8d55029e37bc041821b1b1e358c13e89349b1f04f406280bd03c2077401981e3068643141b58dd69aab018410d824d1632033468c8b690106052c09e80bd157235542cf837123d9355688091df03c6077268cc0c50a26143c24f851523fe06825b4c21b029604f406280bd156a467c2fe86010da21b0430c862b0536167c685850f0a2a2d7467a80cd045d2d7606291ae9633052c0dd8d09036606dc126814f163223be55c827d21de2d7415b8b1115b2045421d88ef02ae2b3a5aecd55239e346255ccab9156d252e116915323d2052c8a98cfb045a152c29f8263029e433c47c91ad1b1e448c5ae8db5018a144c2a3853f129612ea5aec14b19f6020c8d0813d00c208741b88b6923c645340ce86050cfa177c32280bb243e03246d48c87084207d45ae921b89b6355a8a6c4a71b4e252e8368da90842252a5b4c21d00c2033405d85d70bb61b4436086190c0208bc0ce851509ea127c5b45123829633ec04191a1027a02f40308155056e478c066820f243636d41b890c503c607746ab912303ca321c8a68d1aa437083c06285130a1e127c28a819d23ff419c11748f9829623e40a791ff22a633ea8ffc8f9045a47fc0dd91531b6547fe47c90cf045a03142a5853f22a6098c8d6921b041e08748ff91e2a437468406a8061243a0674302867d0c8a487c6d484212435487e06280bd20da0d0c6d382bb07b20db4184521d818a127c2898db5094636ca90dc083027a17ec8f7c28902351af636a86bd0a6546b68d080d5027a01848d6819b0c0a19f42f691c1020a042c1ec8dad1b4e41b46d4842115e210fc2388aeca35b0314107821d23fe35c2867d1531b5d23e6116854b0a7e0a34126826311f2053c58c90ce8bab020c10d80bd00c209f408a8d6303c207740fa816503c632540cd80c90072026c2ea8604a19f24e45afc29112692c660dd8dec956b053c68348f9849a47bc0a580c50a7e152421b88f91632167c14884431a162ad48d685129633052c58c83d5087234142388af8963310dc29f8549163123e621b91ef0a7e152455c8291022a23e40ab8af908722c6657583e9063a0fba55cc4370a7e1524562843b08862ae455a841107d108b60a580c5017a152c29f854919e2454c0a782631a76351c1168b0f0842350c83683431a820fbc01983d903c234cc13e8ab505262caa587d1ef11070a3c1498b32845b053c6a3916122a634ec2a5853f04c6052c6788083027a031405e80611106353c2878515161e34cc0f081dd0066078c1a18d4308422c441188d35019a08441164b11959a2d7c14a8b10961f053c6a391531a76052c678853f0a9209f490d8b191622) (ReplayFast.packedGroup 6 0x2ccc062822d00120334059888119da24d459383d5087e37a42388b2c926b08b40628009019a02cc4408dd1029e24d2576c94b018a08b400480cd016622040d780c916d6053c0a6853f0a9209f466b8db51b52136c57683e922ae36b2576c14d0166252c13e831d1b4d252e062822d001203340598881035e053c0a691d11aae356c6668d631ad2167c5768bc907aa252a576c22d016647440a78d5b126b14fc2a4831d07d1220628791fb0a4a35e20d7c009019203140598b6b029e0534066822d23a214fc2a491f3221247f413e81af19d622046eb859f126a0fa46ea83d5165524d605980c5001203245b58881063a370a440c0b3029e03141168009019a03240d78ceb23a244240a691f304fa47f421084db1b920c746f1810b110106be576850e8167053c0a68009019208b48e8853f0a920bfc1f7893501662c646c7827d16622c9c59991e909b6167c14e81af19cd47a66f783d919d9363e2a4853f05fe0fbc6d78cd71b6a321c1ec90d323fe2f0a58cc5490a7e0bfc1f78d57199a358c6b483d90b3e2f22059c9350a92053c29f82ff07de053400480c9019a08b48e8910123fa363c13e81af053a10840598d84835f2c640d790d319290a766ef8dd70b3e47a2059c22d23a20024064814f220205346c7827d23fa035449a80b30296417c16084211bde325426d829d1a5646fc0aa91c29b1f36bc64384211b1d47f690e90d318d944066b18c7b0842480a49ac549029e14fc17f83ef029a0024066822d23a203142878935220214948e98d8522770f64593510180120334062850f029e0324576c52518fe36148698aec8b6314946a9429d80c200f40b485b103b10026116814b018a44040048d0120da47ec8f34009a20200240a5822d23a2417c09e80c500c20a740a6814f240e47f405d85d90da617d43078649244e47ec914811b244244ea914d22720da48ac9129229243d489667692251b6948ae666922981aa0a1408f522799be356c6d3922581aa488e13e811ea443046c08e80d504fa335a90fccd719c247e685891aa96bb167c8fc45e18bc202ea14ed1010012052c11691d120be04f406280c1017a01840a6814f23e6481c88491fd04fa02ec2ec85dd0da61aac2fa860f0c5a2d7414e906d19d6487490f80d50231487e13e81d71bae167c144829883af09f426d828b03ad4876673842119c133ae6f7842121710a768e8910904fa37446e484210b3e370c14e8343049233aa905d1d11ab647ec9025207a40e085c10c8da723f636d2903d1d11aae356c8fd914ca40b16b41b58d68a3bf45348ef51fd818a46bc8f88dc923fa433a8f9cda71b5e41b42108da8a21316b42108d62a203052c11691d120be04f40308b5d220244246858cf323e6086405d51ff89b636a289dc0d51999442689d8b5d05fe08b48e8853f0a9205340a790bb1aae36d48848cd707de0f646d484db08422f0a8efcd57043236d2884c14b045a474482f9101027a018489d8b5d1b6a355c10c80bb018a030405e9108a36b417c8ef8b33023e03548da51dfa3be09f46668d630b3e0f6422651f58b3e0a728f9d10116ba08b406280c1017a479c884d109068547be1a2833ea3db041c03a519f820e03fa89dc14b045a474482f9101027a01845ae914d01761774355867b2276479c8f68d69233e35728f6cb5d2276479c0a5822d23a2417c880813d00c2453405d85d90da6183c13e91ef03a6078c8f651ef96ba08b417f80c102ca151c29f84b5035147b65ae913b23ce09f40a5822d23a2417c880813d00c2453405d85dd0d5618b417f80090182151c29f84b5035a08cc12482ab052d32fe6738cbf192a03540948118a3d3152421b853f05fe0fbc5998b2b08420f6467051e7845a47440a591e5824247768c58d0aa35b323c64d84212357136c19c519f827a053c6668d6307b2167c210844ca29b085c8fa513ba2022d740a5822d23a2417c09e80c5018202f40308343229a35a410f913aa29b44040a5822d23a2417c09e80c100c2085c89dc0bb2213176c3608641057600cc03091f30605441e12481a6a2032d741b7836d029e37ba5aecb5d001143261a18d5ca177053c0a68dae9b9b441c6ce4009801237340a68d709b9b08b400480c5017a37348948d8b0a1e47ec6bc8367240a35f26e6c22d23a200246a98217029633d413e905f027a031403080bb0bb21b4c2fa860f1b9a35e48368d7d23f6362c85ac4db03b2075c007828b023142c610b827d0022004c08f833303b137360a5822d23a2417c0048d53042e04f403080bb0bb61b0432080c5017a36246e6830305760b048ee4dcd818a127c250920a99d700cc0d341af87b2167c5954009829608b48e8905f027a031405e80610012144c287849f096614540d78211029e42c405d85db0d8219046e6829b1bda33ac89683d91bb60c2415d83428537070c14d4dcd829608b48e8905f042204f403080bb0bb21b4c2fa80c51a0237246ad8cdf1b9a09f406a81c3023e430c21081e916d6370a858c0c5017a42c46e48369240d42c606280bd06da0d9c9028dd68537018489d41af829e002411680c50a2612cc24f814b23a2417c09e8061029a335c6aa8da71b5e0f641b685b5060d00260a5822d23a2417c09e80610e8e3554004814f19f636d46ab8daf0536335c05d80d50bb206bc36984210bea09e408f4009a192))) (q (q (ReplayFast.packedGroup 6 0x1431e48f98b3e23e28ffc59f089947f60598dc91a8237442cf8b3304fa356c8e78d21036625d28f9cd3303ea31da8f7cd4f094a37ca8f3c2ff06020c1c15d82c1220245446ef51b3990e07d46ab5157854a0aa4887c2b104bd442605d912101fd244e22c845d0a7e15244894b2d86de0bfc004845d07a2018459682bb058244048a88306a203023c1a150b7a16e031a596c36f1659432612684db157d419e6b481f5193506be2a3853f035d376e2fa860f1bb537a6004906708ba0f440308dd119da0f8406a80ff021637a285ac061093e486431e506787020e146e84ded8516074a6edc27d042e050404190b49bab023c1be800908b237361c9833e9a8b0b041bb8b2d801201845964d2b801201846a083811996117406a83d107c203fc0858d449a1b01848f18d8119a2042c0814b2d88ba0f441804995811a175c36885c100c207840b88d0d007a06f403b44478582018405d85db0d82190400484468f6b0e0406345b180c2129c0d9863c845b087c041814100c202ec2ed86c10c8200246ae8d330b62356c1c0822d199916c600480610582111e253830907a20ddc22e40b3a09a02ca116c45d01aa09341e8915e83b3176c36086011ad202348858d4f051a2da4030920d0366059c0cd824d19d9045e0a0808300c20e1408b91d123f6143c6ad822d088e190436085db017608442d8411780120e1422e814103b2169c08b822d07c22cac6998d611aa6333408581b7049a364a116c32d045a356a196c2ff06ce0cb22d3c211043634d208bc009070a11741e8814101062cac69981171999111e004838508ba0f4403091b305fe0cb61168d5c83b30e148d7411781aa09348af40b3926a02ca089cdef088e08641b7808300c205ac0ec84a70c7a06dc6c240b3822e02cc6f780090a8e14fc6eb8113019a03246c28c9521d202246d781f51ac6136c13e87b5018e0dd46e484b51bda128459d41d79a8e37bc2a3853f1b9212fc2538b3a8227045c0598def1bae0dac0898daf03ae358c26d832d088f351c6e68746865b045c0598def03ae358c041811103b236140db89950b4e111c4a141d980122cb415241d780120184046910b21aa351c0f082a9054a078c10e816502e209241558d2b0366066c2fe86d10c3208a48748d848227045c0598def06d6020c0308141043e02ec2ec86d30bea183c08991d11ac6136c13e81d703b2003c08c4113822e02cc6f7836b01060504030821f01761764369860f1a8e044c6b184db04fa05ac0ec41138166351c08b8def06d6020c0a08061043e02ec0898d85036e0cb428b8dec865b087c05d85d70da21864156822e822702342ec86d30b52175c36885cd0166020c03081f503ba078464a81e302ca00e414c809b065a044c00a4dbf83d247bc14c4db58942352a059c93501652c9e1b98b26926b023c00487c186e624d2308cda31b690a760308d4f1b1636fc0db918e853300e404f40b3822e10846ef91f10286020c00480610166357410c829d0c2236a43a180bb0bb2176c2ee86d30d821aac30786010c5a375414c4743819a1d0a308cd5d04fa167c3e087bd018d0a7608b84211bbe02cc6ae821923e2050c0418061053a02ec0668d7d21d236a413e859f0c2208ec15b8d968c230dd46e18ca11bb6128459f429d822e10846ef80b31aba086400485db0d82180414e8da905520a9412486111a8637568748746853b0dd46e1827d053902ce08b84211bbe47c40a18083016603340648d7d03ea323a14cc2190012350c14c8da905520a9412486108533350c0b582190286020c13e859f03a60a1c14c40b380c2023488581e11a8605c410e80b28c23018486381b71b2e0ac46be41178012177c08b45c58b8a18422efc08f06fe24d208bc3790bbe375c08b80830012143c2928d85165637b46b1910f041a070c0668513093e01846d68dc923f6351c0b5912f0c7a180419886c10c2207626d6c0cd06ce0a6a6c7c5090a2a079c8614ceb836e08bc83390c6965b0ac46ce4719819a032463f461f819a0db4252829a8c3b06dc31e45df8842050c041800900c21c641bc850f0a261454292849f16562c9c6d48d5d1afa376c15280cd041a070c155822f0c3a187c360867d0c02177c89780bb1a860db48fd8dc28e8743a46be47198842045c00483790a1e144c24f8b2b165a2c9c00483790a1e14945958d7d1bb6070c3a18719018d1d0e6be85930e852cb62108143010616b488085b11ace0db4064821105352cae04681e1004a2c623a1c089191e081c0f48742963302340634117822e2c646d790e51b392c6613e8b191ac6009401081e0822f0de40048117164f023c49ac343004e031a08bc3790a26127c2878525126a108408b80831b5235f46ed80cd22a647448fd8d5d1b8608341b6829a926b108413e8935004a008401380c303c2432258cc00904fa358c576c08d230524d6210800904fa24d4884808d1296370c559c375018d252e04681e100660dfc1a1493584fa108400482ff06f208b46ae808f018d08b61bc85470a7e023488581af8976144a059cd25017606cc01e8ab2801303140a58009019a03240598cf518e2434c8d791e68167002406480cd045a03140a6814f01662dac0d78881129624d46d78dd71bde09f42244935929606bc00480c9018a02cc5b5814d15da2cc459989350b3e47fa49ac1af15da) (ReplayFast.packedGroup 6 0x2cbc14a8bfa9103142429f854705fe12fc6f4808300c22da405d85d90da6192440580bf06ee0dcc47781e111020772477cd69126a129c2ea4883894e44345fc45099bd2202c089808300c2220c28492010176175c36885c111de34366d38d3b036e0c5c8c78da491df020c03080bb0bb21b4c30785f506f2202c08980b304fa2ccc3d5811f023a003c09381d303c607a40f291f700c202ec2ed86c10c02175c3688619036e431c85a8293233114261bc80090a122cac6ab45099bd20de440582110a11220e17f8379035d22060b281e31105202e08980b30012202c4408d8b13d235e48938375165623bc6a949e98e8e34d46c585470a7e164c17f84a7097e2fdc597896d036643bc0e484db039a35f44f490d3040d220640581130106002403083791b122cac15485131aa6092424f8d0d110234d482681bb042a36140a18cda9a1b00241bc85130552151c29f82ff097609546b6480b822602cc04180611ae205048e98d8b043e02ec2ec85db0da61b042fa860f0c9217a44058d79224e34348e891f91aa534361ba8d711b16050405985931a6a34346c28b2d8b3e149c5ff85470a7e300427a84b717f5202e0898d710282020c03091d31b16087c05d85db0d821904059880b1b1637b41bb8b2ca3a7044c6b8814123a6202e8e8880aa3a7044c1bc8d71028202cc041800900c2169c69a80bb0bb21b4c2fa860f1656354c8e992209017202c6a951df84fa093455b514589b6485c4b740af80ee020c03080bb0bb21b4c32485f5016600dc0038003000a00e419a811b1106326c1a2812703c602ba441c08300c202ec2ed86c10c0202cc0db90c51106066a686c00908ba0f441f08d0c8a1314240048b2aa21b45145fb4ded85fe14fc2a384bf1ae234d46c58d8517fb167c2538bfa9017020c0308113240202ec2ec86d30bea072405991d3023e035466845098106018405d85db0d8218042ec86d30bea175c36886190b8202cc6998d57036e480c03b849f00060014284811f03361454147822e900736141ec8cd08fff0bfc6b18d5d199a0b0488683d90bde191c18047b598022ff427d8bf8822702cc00482210ffe01ac8e8811306ca37b490588810f6a1844063880b09fa200a3dad1f101660024224827d1b9a1eac3da4ded86ca0bfc59391af0c19044e08990e91bd341348674113a1d2044c3ff91d100d608840598083001201846a28881240e02ec2ed86c10bd2477c6f492231bd9477e3088b27243537b66b492311aad35161bb837903b213fc6a28bc3089135161ba8da6978709f42cf8b3289ff0de41ba8dd083b30dd46ad41138ffe4744059800905fe076415482491a8a46bc6d18bc309fe244c0894d4583b21ffc00482a90492474405983791b462f0c27f8377022523e647c80ba89ff0bfc29f8549086e0fbc27f4bc38ffe00248e880b3010601846668b270432338405d911f11f348642ec44ff810603541ec8bc3179213fc8af41d98ffe474405980830012018447c91af23be02ec2ec86d30c9237b46a2808300c21ffc8e888f9235e477c05d806b016600240ec922384fa1eac06348f98ffe4744041806111f20de48ef80bb0bb21b4c32483790ffe47441bb893491f31ffc8e880b301060024030837923be02ec2ec86d30c9223e46f6cd570c222c9c88f8da891f3020c03080bb0bb21b4c30785f50166076413e8dec83b302cc47c81d8a2af10441f54de9a3a201ac0598009089211746f48b271b9209f459887ab09b61ed46e14dc987a201846ad83e1199a358406a810b01fd11266e48d631bde41b413e84491bad35162ed86c10c82176436986490bea1ffc8e880b301060024030893508ba0f4459383011a8a004491149358166020c6f78d63126a375c88fc2c12355044e0898d629a8b176c360864123a235146ae4ded823a047c0078deca19f05040a18dae8fff00242a5853f22ae1ffa66dd11f01752d7610a90c68fff02cc0048b5d219e0d948d791950ffe336a867cb5d219e48b68268daea19f2d7405980090286433c8d786110ffe369c036906d243736a406391e7811a486c40147ff8c2234ec2a3853f05fe129c25f87fd0ffe031a867cb5d1a76020c030837306ea0de46d48da716d2184416084a722712d76059800916ba41348674dcd86ca002422c860d011e3732867c36523ce47c46f7836f06d6433c90651e786ca46ba5aed04d16b944c6004845d07a201848f38de89b6b08c40ee4b5d816600246da91af16ba351c6a7859f100e48ba5aec141010601846da91af16d202ec059913105fe41b4916923304fa2cc45ae8b32a46701b4004922900da02cc00492318b3e48be40580c6a45b050404180610176176436986490c1e17d405981d9217209f40b590b1066a1eac08e81d3068a026409381e3015a326a898cb69016600242a3853f097e483489884a70ffa2cbc5fd827d2457167c914cb191ac544c62ec86d30c1e17d40a080b3010648a26dac37916d236d41ba91fc9b6b02cc2a3853f05fe12fc8988d471a9e167c6da8bfaa263050404180610176176c3608601017e02cc91584a7165e2fec13e82950b3e358c89881a2a4570504041806101761764369860f0bea02cc914c1d904fa48860b58ded0239487631f92198da6192219fc08f067d48366e48dd10b3e2ccc403827d1632356a901c0610176175c36885c100ee)) (q (ReplayFast.packedGroup 6 0x1d4180822fa1da1702089c071001233ec6ab808b225502ce03880091a0244ac6ad40af80e20024681912b1ab9029e0a2814919cd01c600480b3014e033403880af0e32022486987430226368c3a389e91a6a35e41ba8b2b228a354a089c37921ca42da057d0e900e308bc00480b3015e2c9c08986111b52136c4b780b3014e08bc05781130c2200245938da909b601c4451429b9a7618442a3853f097e369c2538bf6822702cc089822f8166029c06680af045e1c648268d711b16354c0448d852216167c69a8975014e033490b422f8166029c06480af20ce41348d9822f23a2358c2cf88a500e225d2117c0a7019247cc82680af20ce0024059822f05364834036923124510a6e2a3853f05fe129c25f87fd24562fea117c0b3015e151c29f8375097e47f42538bf717f613dc1c787b4815f0de48d780a7019a002405980af022635c208bd0f50c7d044e13e893d014e02cc038887c814f02cc0048113014e0d9405c81170536368c3a3829d06de458c5959205036e08ba14dc117014e0d9408980b3001201bc15282a90a1e0aac12485150536177c27e806b04aa4134063832d223a1c9a27ec0b9209a0cb427e91611a8d13f60308cea865b35f41b48d848537002414d85df1aba0da48268d62822f029c0598117065a47c42d6827d16622ccc27e81948b5b029c19691f1232a36bc8368dcc865b045c053836500120cb403591fb0bbe16b46d383671b5116b61b280090166488a196c0a7065a3444916432da09a16b4059811704fa0cb46a381b7127916b6053832d22c206dc08b827d016624f2284c1e913910cb608980a7065a449c1b4904d1b0911261318337961e2c42196c0a702260d9c1b68d7d1baa361208bc0a7022e47c40ca836f06d64134488429da252362a08bc0a700120a6c6ab829d0b5a0cac1b481171ac50a761b6832d1baa358a14dc365165502be5958d52814f044c05380af22c908be030806f0a8e14fc49e897512de13ec0e684db09ee25b4834906d097d02be053880b0166002403782a906f202bc0358255223a1c9c06340af814e002440580af041a08bc1bc850f0a2a0a94155808300c241346a58d470386050c68c422f901602bc1068009014e0aa412482a5055601840db90c70bfa1b4430c822f0a2a08b61bc850e815f002405382a9049201841bc85df165602bc8fd89130ffe356a057c80b0012029c1bc8b2b1ace070c289849f05520924041811100c234cc8269181222e336a053c80b022602cc04180611bd202bc8e88d550176176436985f50c1e1924116829b053a029c3088da720da36a48f384db23560cdc0088013068a046c0ea812703c607a40568c86814f35146aa8de9010609f43d5811f023a003c06980d5024e074c0f181e903ca2dac90f80a6853b0a6c1168de9010601844058113015e47446aa80bb0bb21b4c32485d70da21734059829d0c22447c6d4808f21a60dcc6df8c86853b0a6c1168de9010601844058113015e47446aa80bb0bb61b0432085d90da6192430785f50166002413e8b3116661eac08f811d0022003c069812703a6078c0f481e5053a029c5e184fb126a0c241e8845c814f331464d8d3100b2029a14ec0b304fa1eac599808306ee0dcc49a91ad0b3e029c66280591a610a6e1168de9010601844058113015e47446aa80bb0bba1aac33d85db0d8217a405980090b2635a46ab829b1a8a0a7422e84490b3e149c6b3851718010a766b480b307a237248ff8448853702bc8e88d57045a37a404180611016044c6aa80bb0bba1aac33d85d90da617d40598111209a46d2116cde90106202c08980af23a23554116829d06f2144c8fd849f1b4e0a6c6d9429d80d602cc004827d0f56460a116d1d106f2144c8fd849f1ab60a6c6b340af9bd2202c059808300c214245b480bb0bae17642ed86d10da61b0430c85f50c1e1924300829d015e08b46d3861120da36a48d582bf062e3692116c0b3039235145b48de9010609f4598811f001e074c0f48b6b045a459c6a7422d9bd2020c059827d166601840db912f11de4892057c29d1bd2020c030850916d202ec2eb86d10b82202c686829d1bd2020c030850916d202ec2ed86c10bd2044c0598593015e353c6958b2d1a8d02be14e8de9010601842848b690176175c3688619101602cc0db822d011a2204057897511df13ec27c8b31052208ba057c80b036e020c03080bb0bae1b442e080af217108b614e8509016600246b485ad1ab63514195806d045a48c42244881811a02ec2eb86d10c32336c31e824902ca2c3c0ef81e304510a766f4808300c214245b480bb0bb61b0430085d90da6183c2fa85d70da2170440582ff11020a7413e8d3b0c2206dc253912e853b14fc2a384bf022602cc0418b3116661eac08f811d165e003c069812709f6074c662829d03c607a402d80a71935220629f85090a8e0bfc25f8b691bd2202c059808300c2220469d8d570c2206dc04684a717ee18f45fd816509ee220e0ef81e3218522062848de9010601845b480bb101622044ca8d32910302cc284853f0a8e0bfc25f8de9010601845b480bb0bb61b0430085d70da2186440581b7110223bc04688830a2a430c11781e3161e077c12481650335220e29f854705fe12fc05988830106018405d85db0d8217a4320880b226237bc30f8df291df0bfc6b49175094e) (ReplayFast.packedGroup 6 0x33409281b701ae22920cac1130166023c004819503b304940189178832b169c0ca832b00e201846858cf519e2435c1b780cd036e480c2d9800b033906568368071001201841bf894b220200c416290a519fe33d46808cf119e600fc06681b700ee170436885fd053a44ba059c071024202cc0ec91d10f6a02cc0ec91d103ea022c004812501ae044c38c914d00c206546708cbb1aba00ec083808505fe02ec8f8917685ff018485f4195816607648e881f50116002409280d702261c648a68061010e0bfc0ca80ba85ff01c409091d1088e01842eb86d10b820bfc26d84ff19510bfe2eb86d10b82018427f8cc483b320a408980b303b22da417f808b0012049406b8719066623bc893433381662da408982ff0a9614fc131833309fa06561b4836b032913f68c981e3010e022c004812501ae033c87381270e32018405d85d70bb61b4436085cd0b8217a43ff84fd0bd642546658ca70136041c63b807303ee45f22f5c08700c202ec2ed86c10c02175c36886190b9a078c0388121036e08ac86284f5161e18f40d0832f000a059c126809f199207dc63644fd80c2334465686491a690cce0458009024a035c067882b0bd50bfe0388d0b03ea33d46818cf1010e0dac41481b7019a0234038812100c202ec2ed86c10c02331c1268cdb033613d40b2888283b302cc0898071024207648e881f50e321ed48a6833300120bfc1f0c53f0a920ddc881433383ea022c004812501ae033c17f860d00e2048403083e1010e02ec2ed86c10bd2111c19984db23d2467c662433380c232a41998d62888f1d0c67643e180c235746708cbb1bae021408383d92211076617f81d9014e0ddc44041d9822602cc5b483e10116002409280d7019e00bc29f871905fe1524223910301662da408983e101161c640048125005e033c06b844705fe1834030861d0176176c36085e9114602cc0898b6907c218740458009024a033c2a5853f04c61c6417f860d03b213f48c981e30be918762a4853f05fe0fbc2a384bf010e377c6708dd722a20f643f745f5836e0bfc29f8547097e018440590c52186129c8a0828f19b513f66be91e319a2200c043915e83b30f8404587190012049401780cf01ae111c17f860d00c2076427e85f51afa02140b591510c39111e0f087fc87c30bfc29f8547097e18340388d0b1a0633c441484a7010e01c467a81b7019a111c683859f131d02ce038800906f202cc1f0806b23f6340404580c687c302cc1bc811300120f840458125004621f2485c90b12120a4448b48a599be229465c487d8012031a1f0c5a700e2002467a8d031a0233c406681b710fa11741f08cc71a0a0514126810b1b2521f60388009165633cc0b5808719ea06dc0668061014e341c64190b51b1d02ce1bc8009016621f2477cd4319c232ec0db88a5849a041c6c94881801214fc2a49103014d1c6600490fd0e3107661608367010e169c0458009024a035c06780610176175c2ec85db0da21b4c36085c10b5217a430081d91102228e6658ca722ba467a440c08b0012049406b80cf00c205ac00a803b195a327c0db824d218d07660458009024a035c6a98ca9199a0764699487d86f2044c0388cf51a0608440438513093e34246d68829a09a029a2d8d2011aaa354a27fc03b23d907660839154822701c409080092362076467d861101160494018811309b60d0e8bc8da88227044c0ecd1b1001207641a191d1016616c21a1c1d900e2002427f8829011e41b41a18d0100620492414c4ff2362076400480b3105117ae0308ced1ad2353c0a2824d0ffe17ac3558603218e06ec6f9482b8116002409280d7019e01c40908061010e0dac26d8d3319523334083824d01fa17ac35585dd0176032487e8c7a8beb029c0458009024a035c06780611ad237bc3ff808523e217ac35585dd0bea02ea414c071001234040fa806d163113fe0ec800909fe117422c82ff0a7e15248ab44ff8a7e46c42a382ff097e2da40ec80710012018405384ff0656023c1a18031057642946858d0721ae0dbc2cf83031056190436085db017603248698c7089ff46c40ec8009016613fa405c08b0012049406780a719da47a46a7824d22be17d606485f489ff14fc2a382ff097e01c40048d0b19e2341c0fa859f094e023441480c683eb01c48f241d980e2048400481f523a2202c0ec84fe9017030c8d891d10b6202fc0048125005e06a42a3853f05fe12d22d8c071024200246858b27231507d60388377017e048400481f509fe16c4092802f03c207660ec84db164e0dd46e145b186ea34020fac009164e01c405391b116d202fc09080090a9614fc0fa812504c600bc06780d703c21ff406484fd0bea136c87e8c8e89fb14fc2a382ff097e358c2d684fc83eb0d9405f80710242342c6788d032316021c8e781f503c233bc6388165019216c23fec36500e2048403087fd010a02ec2ed86c10bd21ffc26d8d4319c2192465d47ff80c233b466286491a9d1ff61b280bf00c201bc0578d33199a021c12680bb224245c23dac14519da33843a1c4db19991926126916e8beb43f464d45ad9ad2129c69944fd9ad234cc666859f049a2c12199c3d9233d0cb610d8d32853b129468440b38116049401180c680eb01c46798ccd0116002409280d71952041c01d812100c20dfc1c28383015e358c059833307b2)))) (q (q (q (ReplayFast.packedGroup 6 0x350c6be8dd700d2462403291f11a4a06c40d190cd191d05666928d7d0b263574102827d2245044e03a80b3001202bc0898c4100d24334090411382b2044c09091050012413c62f859f12ea475461f41a383e2032c862415982260aac2d38141010600246338def00d246248f88159219a326a0accd31019607c40ac4113811a002462391890226065600e804b1652077a089c00920aa311a057c0b30a9614fc0578263220a044a0accd4f1a6201940d890c4824302342c990f103b903f613e80830c1e376c0e981e9193502ce0908075016602340f0817102ca169c2a585470a7e03142898263093e03f40e5814f001231048278c5f187e30e40328b0f033a03541268158824302cc04681e1004a460a07ec0090a8e14fc0e58c46816705042a5853f032a0314289849f01fa350c6ae814f04c633840598dd681fb0654062851300ea152c2a3853f029e098c09081cb01f904860a7849f0b4e354c6998d63199a019421080d5049a359c587815903720682057c075015e04840d140af8b26081c2a5853f04c600246218d531a66358c6668421049a02bc4de41cb863e12ea0cac0750b4e05040418009032a315c6a18d5d00ca05ac13e9105035f35746be8593040e323c0f480cb1392074c4e8860f0da6176405d844522ed065603a904d032a068c0909105209a03f2090c27d00ea169c0a080830b26081c0d7812103d2032c4e48741139a10841988d47017605ac8f041af8012413c2848c30834709f482680090b2615246238d8508421eac8c482051a2a27240f68c7f009602ac85e8325064e427c6568d751b020ed45904195a09a169c0a080091886354c6998d6300ca0da421091050012310c8268d63010631ec06580bb0bba1aac33d91bb02be117c238844b1ac20f4c18f8d5a8243164c1038c7f192a10844e480afa31231d203ac0090a9614fc2a48075015e33ec61d8cf12362342c55a84370b3e0c9c1318cc71a0a0fa412683d515d502be0908009189a0c7c057412180ea053c2a5853f04c646c4057831f022700246208c3918ce413c62f824d024102ce12680d50436019413e816b156e2b140d1844303961812057c08300ea031489981af0c1a02bc6d48d3b0c22369c8d082c1094e335c06a80b309b6355c8d991cf1a36010c00a85a90da618fc89690ba816703140d7829b0842053c6d740af8a7e01d406281af0a8e12fc05e854b015e350c6ef9151032902be03a814f00ea03140d780c1017a02cc0eb80af022607820cac26319c2093455e8aff160a09f414884f71aba2b4c6da8b00815f02bc6b1407580ea00240ca8c4c80eb01d404681e1004a2acc0ec419580ea02340ca81e083b301d404681e1004a07640fac377018d07668d88075011a07840ca81d78a7e151c25f80091882319c629904f17fa317a0cac0250227007403e40b9a286027a03ac0751bd220a467d4075a36202d408980b900ea002418f8c4c80eb152c29f826300ea09f40ca8d4319c2377c032816b01aa09345628abf0b3e13ec6eb81a30702117430283d1039719f42f68104832b152c29f826304fa0c7c0ca40b9822646c405a853f0012151c25f81cb189a36a469d8da70c2201a425384db01720a6a0e5c53f2362151c25f8113016a152c131827d0396350c6708ddf22a2093455e41cb822646c405a83e1016506560048c41187243246334113a36202d42a5853f04c600246218d571a663334126831f022504862cf8af08227151c29f8d5b097e16b413b8abc81fb152c29f82630012310461c8c4d209e477a05ccb3b022a46e448240b384fa02cc26d8b430b3e075a059c53f0a8e12fc6e88def084202ca05ad1dd0a0902ce13e8bc323de2cba057cd690a8e14fc6ad84bf0b5a175203ac075042e085469d4075865a355a038cd9708423672004c0b3022600248e881d905fe43f48798071121a46a463a4071822602cc17f874700120764045806b018e0e140388cd1028e3612038c0b3001201c408982ff0bbe1d1a038c0b300e20654874871880e302cc089800923a201ac05780b901fa022c873917b024e0bfc3a390fd21e6031c0fa8071041a243465480750446041c4244071816a01c40908cad1aa631fc01d8107039647220faccd1041a333207ec07103ea33cc10691b119e902be0598113001201ac03081d9011604948bd80cf018e0d9407e80bb010a021c05740fd816600241548255049201842ed86c10bd20ccc8e580fc866702cc004898885ff43a405941d98166044c00482a904aa01c467c4195819a02cc03891b68227454c059c071001202cc67d808b024a00c41a180710166335c67d808b0012049406b8cb3020e033c011802f02261c640908087032a34ec8e88d570b62136c30882ff03b20a76030829d01750bfe1b2836723f6369a14ec0610bb61b042f4910701f906560598cd7032a07660a3922c832b044c0598d7100e2335c67d808b0012049406b8cb3020e1c648aa85c10da217942eb820f010e033c03080bb01fe0d941b483d108ba36ba059c113001202cc836819523a216c42ef829d20da023c038800905fe076468042ff811e00240ec80710012018467a8cc720be342c066836f0176176c360864106e6440415d830107a20f6422e8d06832b02cc8368195053b029c1be8880832b044c2d380b320da023c1958071001206548938d011a82) (ReplayFast.packedGroup 6 0x3fb2346c3a7078d199e1d08422833f199c0cf4687a412471c04e468583fa167233ec2330cf708ec27582088cef054c82c466f881a0e9c84f466d857a0c02335c3850a21199e89a83068c7b00e4064863c802b03fc8308014827304e41af80a88cc317ac2f085c10c8e01dc00383008caf15542ce45ff833a17fc303858b0c8e16bc170830507ea135a32ac3d9020903961da80e48ca308042ce4505a1ba1412324c3750175064e01781928c830bbc276907f092918f604d91c503a917162e28076859304dc2ce42c785920b1c2a9463b841e06c4130c0cb008607c4318425984b2151413046398342184e89a8302852f184c8f58296853b01ac14e463586e2437a318c081224918be032863c8c5b019466d462b810e36b230fc20f0c3d16ce03385b28c5302148d24625810e447a311c3692259187604091c88c37155482d4619886641c2308c05920d5183e0368ab28533020414c460d80b2062a2c8c5550b2101de030807680e70184039407980c201e208cc0830231066e032819a813f020404f41d5810a075208dc0830235047e041811e860b019c182430380ce0c0a04dc08101350c0603383008613019c184430780ce0c1a08ec0830239067e032819e833b01940ce41a180ca0682082c063020903fe03180fe8203018c080410380c6040a19ac08706690276040809c8673021c19c46058d9219ba300c6c90d2d17f636486668bf71b2431145f58d921a322f9c6d50ca914de36085368bd71b4486045e98c6a17ca2f2c6870d09177e34386768bbb1a1c33045db8d721a922ecc6b90d31175e35c86568bab1ae434745338db214ca2e7c6d90d3d173636c86928b6318c435745af8c621a722d6c6310cd916ae318863a8b5319f435645a78cfa1a6a2c7c6ab0cf51636355866a8a131b4c284458b8da618e2299c6bb0a6500562d780148a6f16ac00a45098b520052282c06516b913fe06a806321fd13f62b8909a893b016483740ab811202aa24bc557092d069e03581a6867b023c19e4341811e0d020d5c06b035506a603581a8835b01ac0d641e1811a07821e4c559079102a604480a8815b022405644958aae125224dc557093912662ab84988893155c24d43cf8ab20f3a1e5c55907950f1e2ac83c6879b15641e644478aaa1632222c5550b1d048e045812287c300248b443438ae2421219bc00918cd0cce0048c5e8663002462d432d8012315a190c009188d0c560048c4285ff0024620429b801230e2111c0091869077e0048c3a83bb002462641d98012318a0ebce110252380a0e9c36120a1072e30d860e835f0504032824d23810496235845281fb053c234815e817701b418a40b98cfa18ba05acfab049a3cfa059d0e900e101f6318865080eb020406581f10086026a038c07500e2022c004814b024a008c00d807d18ae3134043814b21ce04b409390fd0012311c61c916d186230d41088063028a0104059809b0b9e1b4c2ec80bb06d2413462f40b38012078c0f49193188501d603a806b00e2022c2a5853f0296049401781a704ba0adc65240af80620bf203ac0710116052c092802f03c201c42a5853f04c6022c0a581250036008c08880750c49029e0048c4a80eb01f40048c571886136c8d88c6680e301d48e880711a0602d40578d0100ce0d9c0538cf519f6002461d91d119e6085c82f806b231201f46778037009601440f28c7119fe331c0658347028a02e2053c07100ea47448d880b480e301c403a80a71ae2002462691d11aae36a403585950b26462403e8d1b040a0134025913f00a207946598c8703ae3692053c009189a47440358593014d01c603a806b03a602cc07e854b0a7e097419b904d00e103f629b853f00fa44fc0b18271083a162a059c1d303b209f403a91d1039616c40a0806b0b260aac15c918900fa081400e804d009644fc05981af0492484431486d301fa35f465d8c8f18ea04a446540fd9bb6362c698816901f906be03585370a8e14fc13681ab0b160c8425a40b383a601d403581cb00fa42bc025804d003a164c8e89189040a0aac0ec827d0b62050482f80af0352069c059849f04924134908862b0c5e18b4360867d0d5619042fd8613197e07746928169035d07760a090b106d21084181922683a7076413e807523a2074c00480af18a614fc2a4904d1872413c62f83ef2275076603a91d1039601ac0048c431aba354c2ca8593231201f4102804d009644fc0288ca918f631d46ac81d786c604a41a388cc839701d48e8806b0b2646c40eb80a7832a029c035854b0a7e08cc88a82b70395075e8e881d38012319c82681d28397007412e81a6834700cc17e419580d646f20acc009056e312a089c31107d502ce03387170f5a1d040c28d20815f0e0c8fd40a7a19a082203ad04d015e340c043807519f633c42d380a719ea002461d8593231206546778cf3040a06c40f2890a814f33ec0538cf500ca341c6418009187601a4155918919de06c40d190cd18e102be03a80af1b52413469d8daf084235c40048c4d2312346c0d881951ae2346c2c98d57040a079448740afa09a02cc03a8009015e315c6ef8dd70b3e06540048c5723120562057c113001202bc0e58c5f032b01a40469189032a01f20e5c54b0a7e072a0e9c0091886413c5e18c5e839710842244113816601d42d3814101060024155811318ae)) (q (ReplayFast.packedGroup 6 0x32fc3754d079e0638340dd8ef48e271b9c39180fb0e2534160db81b31ef5340e277849a9a0301b40358cff88f612ea67dc06d00d23a040db8fde99f3005c012819099eb199433f4cf3a0aa33c600e81a68b6716cc0ce4cef82ce33b610e819c99d703c40758ce788660f1a670c01f004e00b4019902b0795337e062816099b742740d3411f8842047a66bc149043e47d2082c13f01aa0412668c2d30aa5333600e80ea999705140824cc988222cc481e4cc78bb619d2662c86f11c6038c52f4cbf8e0a038c3b04cbb9dde3bc41eb8ee099671b14345848a995b0e9c2bd85528c93192419449898836427a41cc477091520be0a68b188a5b10ec417852d0a56137486585a0905f10ec18a87f4904b15742c0481388f61252407c477131213723fac43b08451e8e27a847909b91cce27880a5040d1cae17282f5006902be00d80ae816b02d401581a70e7e315c09b872b0f461cd438188248e5702d439f8c57026e1cac39880bf0e66143427a900e8e5702d439f8c57026e02fc047808d0e563f5c802850d1046136c807472b816a1cfc62b8137017e143401581a70e061cac80747a58bea1ad2395c4f50f411c0e0cc8fb0816b1cfc62b8137016a1c0c223872b0f4a209c26487388e571cd441284cb106d1c0e05a87550e7e315c09b80bf017a1cac3d18735104a132c41b85730b221fd415488391026116c381472b816a1cac3d2c4d3098e1cc2395c0b5026e02fc3d287390e6215cc39285130e7613e42c88cad0e551e963aa8137017e02f426488270f3e1afc2c887f1055220b422d880f0e0710fc38140b58eaa1cfc62b8137017e02f46598571055202d465d87a5107a0a544178830997702fc26987150e760a54399882f8a1e13dc7fa40b58056069c05f808f011a1e8c41c80b5052a3f54417850f09b63fd2659c73f18ae1e1c6598cb989a61c42659c137088e1e3239fc73f0ea932b605f80bd07a210fc22d900c9953038c6384ca7830a1242652c4151895327e2b884468e0702340458f5f1fe20a5413e870301f63cd264dc0fb1e85325601581a68e7f0a0c39f4c8fa06a168a643c5dd076d320e04480290032022c078813a98ff139c2ce4137826e09b263dc089011a081c10184ef0d9d31de20b83c698af0224046823118ad31d62cd820698cf15dc0894c638856102c440477b852a40ea3b8c1850ebf11dc246474f89a6160a09bc08f01120064046802b0aaa41540d38c75056e0acc0ad80710e9e1d54388813703161cfc63181850ef61e140e68c670b3a10d43af8771065e3b4c0f88fd098cf02fc27684e70735318e0468c66826f0acc15b808d026e00640158c6309de0642633cc6718ee09f47b58e47036e3df263bcf771e3a09347b24765865e108a383c7070dda038c3b24c758e0e0a143aa42518ade0942638c39f07ee0ee2636c32f09c5319e044808d01163b0c7ac81e91eb5318e044808d056e080a62fc4cf0e71316e357820898af13ac10346c986ce1b22629c2090d9f006401581908b6f16dc36e45bd8b7a1b3a626c43b08490a6601c9209238e0a623ecc2810fb1312e2b98444988f015c055417d82fa05fc2a94c43a0520fe421c8c418ce220a261dc36705820c2490e8338987311a422d4c35856e08ca618c1c31f612ff60a680c697f3053c0634bf7829a0ad415046d78dae1b0a5e1c47720892dae8218582891f11dc2474b698a362d762dc86ca96673ae40858ea28dc71b8c2124b3180da0f9a597c4210669185e2d88616965b01640784119827e035408c40e5808e0392594c0d101aa3a921b0c361015613ac1cd4b2780ba00d2590c16903da2d620e5c20d0452072c5ac4b11841a05a40f281d48dc30dbc2508302862b177c37086750bb613dc26e85290b4104de1028207231204dc097865103be0c5413e81dc961f2c3c5888931099e2a6a588c4d3099a24a2587caad125e134454c4b01a06a168257fc1991f492bc61f9908e95d711d42464ac5873e0fcc1dc4ab7887e465c55ac4630bca1b82559c42b078d03d62ba844681df03d400d80ee93d313dc2d1434d85ae0d324e4c555210a26f629f859c932b153424a4989891625be2fa86a29297173c1a6493d8a8e167249ad0850a82125a48bc43b08c5244e32d868b091614b41db491185b60d32487c39f121b196c1db490b8aae1672482c57b07dd23be2bd825c91970e9c1e548a5887e228e1fc846291070bc41e74881874e0f2243ec2f708912126350882b8d661462329c4f709c1173e2e7865290531a04230480b85e241d2401c43b084d1ffe07483cc8ffb11fc23e80348fdf055c06347b5810e1eb6040834a8e87021c04287428f571b1c3514747a33619cc36385848e8711dc271427f847a0a5413f4741874210a2005c0650c8a44dc868913d0016067238cc089018d1c5e00d818a8db3015c05446d580b20642369c6d5027e1b4a36ac6d51e2a051c7b146d5828a05040a48f188da7050c0a08f4a8da3070c364c2c10d830c0c35dc22f00ed07d60a781f48d73018c1ec862320c60412357c55703211ab601f80cd038601da355c04b01511a961bc850c8d3f13c41b1446d88da167234ec03d00ed1a6e292823a83ff42f4099805303fe02a407a869988621a5e2ac859c8d27022409d468f88661672167c2cf059a154a0d7c24d035e43840cd435f86be04dc05440b5816a) (ReplayFast.packedGroup 6 0x1252855c4f30a4d426626185829817302c1f98bd8a12b0b6c839508f856e4154053508d86e644025dfc43f177d41fe01781e0a01b031480650778502287a83ac281144941c65108281146d41be59690a5027541ae35186c70e9d41a62a684b4a0cf09c468b505f89ee146282dc5690526168a827c031003e03c280dc28511bd17762ee8690a0334404169c2d3058a12520bfc17f02e2125a806c1e1006644027f8c4c7176a3b8677086dc9fbf15dc25a4fd185de204a7e6c3ff087631043fa4fcb85ae204a7dfc6c50b0d3e6e23d8f9a976b159427c85a095d72bac28d81b109552eb65d68bb49f3715c425a4bad89f22eb25d7c4f709f62eba5c5c43b087e2e2a7bbc4f709f62a823fac3a10fe93dae1d785528cb30e843a08659076d3d962218bcc9ec710ec6a34f5f88863fc27acc0e321313d2e00f81909e6b286c1408a309e5b41dc2c34f1d850228b278cc4f517651b5e36b858489cb11e427d84e49e2b13dc8564f1391d20a2451f4efb91da0a245214eef83121122770c6c7234d05760a5815c9d87052c06348e191c20a2451b4e8992de1232740c55d2089399636285808f571eac3294e1194720a244714df391b60a245184def91ce0a2451e4ded863a12e26f4ca29050a23a26efc0d701e522261fc88889bb7288414288e09baf2a8427d8aae9bab15742b18a149ba3288c14288e29ad335a46e6c289050223526e4c2811235370e1348d989b5f289c14288e69ad3235c1428a168eaf1c1414487568da30d9c3684631819618c2659c4c31965316e2cb8c5a9ab315946ac470389961c0a35cc377073506be0a386b8813f086c0d740438086027a296c0651ad1050e27b852c823f050c08f4cad8ab232b261cc14f187118a610b86288c4b0d9c312462380ce188a30ec0390c3931de2158c7682f305e46d74aeb89822baa3f9c29321191ed6091803121ce0314880815100e11eb601380c3220201ac8a980708273014c09c477588f2138a3aec4a70b65109e04387f3205220021a5c0870102370c3ae84270cea175c1a544278ede1ed43ba87ad0ec6105c04180870852109c1ce83a5086e2acc825876a9b871ed41c987748f5b020c04387410cea176c6e18083010e1d0433a85d70f591ed63b78083010e1ed433a88030f211ed62eb85db0f6a370e3ae84ed0f071de43a187829b7f10341e34db5878e18262a19084838f071c575868b0c1136ce017801b032136be12981aa9b5b05bc0d54da98a9e12ea6d3c51f16ba161a6d2c0cd0b65368e2a8825e9b3b0adc6a24305857a0c12360c37f0a1916ce36085b29b2f401480784db1fad364e16d848e9b1f10ac1e44d8b8ad615842b38c2691a315e423d84b4919f059c10d819a919b233446882db119d362624180349adb157485585a09a37346c0db8d6c9b0b2314464818511c535160ae8161046608ec2fdc42f1a8914be27c85a30dba17ec300824f0a5e12aa5d0c3f707f60ff45d04cb38abe11d4659858299db129c6764d8188620f326bec53b0a6a0fba6bcc12f015116fe2df85a08e6f06dc39b46338bca18ca6bac55104c535c60a383d901fd35b60d98f7e9ad302140b585089acf12546b1c54d07993586036806b0aee12ea6aecb5d0a31027e0f8809e9ab7059c0cd4d5989f212a26abc06d0a9a15041f74d558aa215141f74d538ac216126a7c16b0c5d352e10a91469a8f1b5c8d34d4589d61672150c2a11d11350e23d84969a1715342a083ea897b342c73244b9897a150425c4d018aee34026a0c55d0b4134ee15981608d83004c00286c09a6b139c24a4d3385be1e662c585c28e431e6439040f781f203dc8754d318aea09942234d25832213bc2ce4d2187ae3c6a68dcf6d037a3e6a68ac1b1036639e2115d20f045534260db810d1dd9326e71081091c1920360358069101a38740868ee2901b01ac034810b0212382a3f2c06d0f370e9c1f547998fca06643cb45898b121ca606180c108b11c8e35f845a8b131c8c2c4806d00d60f9c3cc8c4b0e523d447e28d2b04ca1c4c0dd90208e5334ac0358c9b1e5a16243cc872304ca0d0c37783fb0f3620340cc87288ddf1b9c68486ee99371e641eb85891896042c373806b00da3efc0dd9018989701b40348e9b1c5e0f5c74a47ed8a1e12f23ccc58900da0f9c3b447238b12312c03683e700d6401c7fe8f431f5e0f5c22285710aea1fb43cc81990e45312e06180c11896116a3cec023002e03c22c4c6eb0186030420a841b08b634842c48161056e099464d879d0e1d326e0348e2f1d3e39ec0dc87128f3b348469281bb1ead16262c486eb08360304061841508b634842aa806d01ea327c3ce8d150a4201a419980c102be167409a87a79d0a3d0c0838f088f3b0304061845b0f39162637580c10186105422d8d1b0b1203d464f879d8f3a326c3f645898182030c20a845b0dd6106c69080690b1238bc7ab81bb0e1d16262c480c10186105422d86eb1a360fc469582650f4e03ec3b44d2b81820582692cd210182041c0b08023002e099438980f103763c4a690c06b00d2008c00b8e631e5a041c0788efa9a37030c036806b093e144468ccd151f963efc2508fcc9a2b345480c84a32035345625284a720491e9e036806b0f361e643d3879d0ace12f4688c46109e62c06580867e9a1b2ad42d24d0b836239f267accf5210134260cc86f6997f))) (q (q (ReplayFast.packedGroup 6 0x153c2a0825ca233052c0b044b18962154a852c57909752fc623f8187092d05fe0bf81e09733052c8524b75a2322e645f84b0d961a2dd2905c33f00e146a623f8ed6a0ff15ec8d44d8b9b164882837cf911d3a06cc7e3465d8cba1fd27e9c925065e247a7bcc2811339279e4f389ee9ed715dc7b54ed789ce125a76ac08f24893b2e7658fd31dae07b47c14ecb9d9607940f88ed49d973b2c0f48f78a01b017424a4be1a01a41fc8374717805e1c5a5e3cbc724162f82922c2c50069468e2ae91a2a4870a0c4d35241850626d291fc0d101fd488e118820a9e3b44040384e739e3a290a5afc5490b392d1e7418fe1036e3eb2394c72916612c365a3828f1619210e13e884295af15e473d855295872b0c56b493b8076482249bc93b16be24da682ce731c8a34147b450398af63daa73dc2431cf53e7e03592229ce748fc7394e7b848a00d2731ce7b1f3e070c7314e7b837206ec73d493b85260a5449d4b178aba40e22dfc55d0b7d2b5e58b829515ad2e6621f8bc697172e2c5cc4ad595aa13ec56950b1a16228f291fc1bd0362396291ed053102f15d41334807902e201c21c87faa027404c2528fc4a4773a1c7f181b71f6148e62bd83af048a154a91bc433205600d407383c8a46b372448e523390d6110c4344b99971a110c5cc4e739f323414739523180b603c2520ca41050228aa561c29305222b0a917c42f0cad48b606c80db0aa548ae2b884baa43f487c7cc81bb1ce51a7e21a869ea45309c412d52278fae489638e84cb0f9d488e06082a504b148862af8bdea2d3160c8d39168a43f06e40e18e589dc33b846a0521d885e167290dc2fd0651485e22191eca4230ff4448520f977223041fb8be486ab0d542ce44e383920cac271520d84e2097a905c32f17050f7622183dc978b0e841cf8bc4a40f0e4c529520581f63d02901c579096d0f761d283dca4030b5c659482b8d1620aa209c573082642128ffc575217947f62b890bca3f710cc1e451f987fe297a8fbc3f9171d475e10f80d323ad36262bb8553090312046c451f587ea2f52425c403109544ce16b9132a3e70ff445851f189a225fa8f7c2e7079947b62668ee12281215620283f910a907ae27b81ea991f061464751e9887615748ba41ef88ee07ba87ec65b23651b5e2ae86d6a0870fe41ff89d88e8f0fe43a341ef89a243f20f5c4cd03de1acc34586a10ebe07ac8ef4979898613444bc4c8f89a2225e2c090430ebd1b8e20183f5112d1ac664786b08b4b159c1d284430dc616928f3c9b1030a24ba0c9c0590325443688689b49d130fcc84a44e9886a13a2620c3fb188107be23b851b03ce07bc74491dea3cb041c79b51e38ace13dc580cb0108c5478621d843f1789477e23b84dea3bb13d455251d388f215b427a84ab833212aa8e5c37f19a244028e4c387018d331e66384dca38b0cbc1a451c1a18628e2652c26719490b3e16780baa37b0fa41f5838108b146ee02980f0a07340e42c247478ac21d1a835c55f20d61e8a8dcc4d3044e369a67accf508c146de18684b4a36b131c27c916ca3671a0489151b1a2aa16228d6c37d067d46ae112851e904b2d7441251a9875a154a8d2c4f72261468626991308cbb19cc32e90e2a33f10fc5da519b80ae04ea8ccc2d721c5465627b905aa3270bd424c518f82de12ea8c6c37d0679462e36585d9095545ee23d917aa30315441f7485b8802216a8bec47b093145ee1888fdea2f3139c6a1517789ce126a2ebc5d70cbd45d683c8584a2e302ac09d516f874240fa7e6c32f1f9931361d08c4c8ad315a42d1516d844a44c2297c5690a5d45a62af8aa4a2cf15742b1855f16094596555916388762a028b0c47909ea137a8aec5630ac2281a8abc9a5050e28ca8aad153150e10e453c5153887e10ec5354315865e0c528a8c91d050e241a8a3d14710da0ff4536514d93620a1c51f5147880a0fe4434514589a6132c55049e790b60fec4f35143817a0582349c08b0d2540a61979028a11b42341b14c7f8aae31fa8a0c4f71a8136fe1d384331b7d050e19781429b6b106c6da50298872310662090289abb3574412513b887e0fe455a8d40a26b0e9c6df5133873a0f1a898cb69234d44be27c84c70a313f462768fd0a25b13b417b8494862b0e942218315084544ae27b8d5d234d44a62dc8518a24f110c2d05125822210a2891c43f08c544861628340961315742b18b0889d313a432b50b7a16e239a5dfc43b177d447e1499196a1e343c4520511d8af2120c2a95119888610ec5e95117881a29e288ac443179544360c28932a217410c2c0510989ce204a883c5770aa5431e3518601095541a683483e496d72dac41c4c87a18e26ba348cc870d210e2e880838b0681440e27d85650b4143fe16d8912a1fb0614822497589a225d2879c39514ad43c614389b2a1df28d414389a692d313444b450eb81c621e2873c5350a7212d2872c373067d236e4d1828b11b519162d38644a1c30a2c46950df8972120c0d350dd887e168286bc28b11c517362e686c2a1a311d42af918ca19b0ffc54550cb8af2097a864c5732109431e1438a3ca1870a1c4d550c181f6198c2f4810ea16342c452150bfa23226d285ec41d210942662af909899a30b4466850bb87ea0ffc5e550b988f213ec26e50b7851626ba85ac055015142c627d8a3aa15f0b4c19e50ad8e56) (ReplayFast.packedGroup 6 0x23400c808918b61cfa080c0d1020119a614488dc889f249c544818513510ece876866882270fc41d98113174a100c38384050d264a6c94e8cc9089d4aa60c289a2a537156452e4ba58aaa15645d292ab2536299a5d2d2a917494aae2aa815b04e2367a1d9c3b30aaa21da6a3c39505f90ece08983f10ab2219c43483b5076621e4955886b086e469c6a386c50ce2218413b8424a55714d429d92a107c908be11787ea8e0f156438387e28d131a24245444f889e031a954c5550806038c475529d8ab221a494e840314b106760b3820f033901ce2e08072a54f08bc03c435986b20bf2952c32925470d7436c52a1862e36ea94fc145247d4a762aa8a76a53715542008a90999314d429d814f07d1113e2278cc8916b131c45a4bb1973a10144474ba58aaa1564533469381c216642ac869292b70ffc20188ac8e0f14d429d806d07d5044e0898ba512b61c1a5d2c5550ab24a6c5ca495b8aae155453b84d11133100c44c47078aaa1564423895508062592089c3f10aae044c383895b080621342618ba5109d256e383855512611c1e1f88707098a13444ad8ba58a6a0c4429d83ea92b7155455147078aae155454d870707e2044c20184cb0aae0c4445947078a7614d41f883ea8d271a4c38341138aae14d42aa85590a76256c0898ba909962e941f541138a6a15542ac853b098a13440898bb092b7155c29a85550ab214ec4ac895f0986044c4ad4ba58aae15641888ba4a537155c2ac8b8f09a225526e3c3d707aa371a94cc57904c512ae2b684aaa52f3ec47a2824d1fe54a5627a8518a5270884246468f8ab21a3a938c9131cc940e6277820a9f4313bc24b4f8588620bdc1e34f71a07200d22dec2950ac6132c72885bd234d39460cc9270897b3dc425e8e509ee33dc40db81b31f093dc67b881bd1f413e8e10c8215041a3e8a36ac16f0da94a4621d8d40a0f7158421c907a8bab10cc2ea528f8aba2daa946c05b078d1d961d28764a51713dc26f52898ac61d3a943c4ed09354a161ab80530155499621983cca0fb130427c856520f92db67f584a51f492c5610d81a08c73129410d863895a72db458a829515a51d761b7875ca0230adc34d4d33807e0afc1a38d331f87032403b4fbb9f7606fc0da8f989f773dec0dc8f68983710c41e74c19883242124c6c98d1f7612847e1498d894a128c80846139d663aa475a836f02ce0af430949819302306c4c28997098226324c5c1851535260e932851e930330644c58983098e2602610ca0d030a266a4c5c4c3099a262a60cc4cb09a2134c60c4c1ba50a30842648c1aa50b13142678c24a50732540634ed1836e3b42940c1ad0352095c84e527f805e03aa93ec0d501fd49ee2158696a4f3035408d4e959d2a108474852778f6a077a93ac2c106ce0c0a939c0392411072e0b481e5039549be7d4824d1fd5497e2778494a42b21b490a8868a39b05dc0d351b1809a03c2677c37b059602ea2d7c4a319de181c2d784d4801b0034009862e9b4b13ac1024b59819a08ac03b49ef8872118a2ddd0730b76354a4efc573081e42122d0c55f09f61682429cb5910b20ffc429485b93be216c4f74b59880a100c4ed484989f2131c3bd47a58a321e9424546dfa07644c414686de8bab40ac1e34297875e0faa13dc4b3065105b613d816d052e2d62246c4770baa176c92f848c8baf212426e434987e60d242eb9072921f0fd44874d3b894e128c7ff4c4b841e36925b7c14b01162dba55cc0611571201e0a383d5247d1fee1b6866c8fd70d9c16083008d0f0d1c3434655828e19523c7c0c11a751df67d6824d1fdd1cde0668076897f156c3b9806d00d61cdc1f891b10fd6354c36190350f1e10fc8cb85bf051a13cc3fd874b04c6153c25f877d22061e023fdc7730186030422d873723621fac3c783f11aa61b0c81a88070ff520ee17884ef1025201e8d8824923991fee035843f1896465a3f5d1b10e6e0fc43fd87730fd642422dbc5670b6e465a39bc7370ff649bc9398807107549ce3fd87731aa61fae36685e50fd6118a937c77307f61bfa39bc7370ed1312e9378fae8e6f1fac93980c30182116c62585890ee601ac93a86fd07f63f140b082b70e6e3f9293ac06d1e86401c1eb8ffca4e71dcc1fc856722e949b63b987d70b1215cc3ed8aff887e1f1a2adcaff24e61dcc936855b22e92bfe57f926d0ee60fe420286f4a4e72bfc3f55271847a093a937c24d1e8549b657f91b18ee646c43c448078b121fae3b98807087e10ec3f5526b9c4606ec7a25269849209b2933c2f11a692bfe2bb857b0ae60304035874b0f1e1df41548751052a1c3c1368afe8fcb10343f2526596ba160a931c54f0a82097a930c1832089497e8ef81830392081292ec35f0ca1496e27582310a4d243e848890f0d8949662bc90a52457153c1314aeb88f601b4035922a8dbf088415c46dd88ea1b6c36e86df0d1618042dc8aeaa4af157c3a7912f8d9616e48974d6389de358c224516d89a645b292ac4e724a70bc44095251896606a234fc0a50d3d21f6276887c8087032c0214bf189de2fc207bc06301ed18d610f86349a1306cc6844613894e184c676524fa26e0c0a926c3a5022a1092925cf071d06041c7a0524983c20822923c0c50a1d0d8e044808f06c540e673d903886270c4c2838fdea48b150c2a280de85d711f41758494a443)) (q (ReplayFast.packedGroup 6 0x17e622e85571b66155411882711b3e345c65781c1021a2102226c44d0225117600d823108b911362aa8559089a0fcc1fc8a66889b1554226929a8bc325644c285b587ea258a2c7ccdd1b8a32dc6e38112897b12f425184a51b9d12f66a684a11a7d117682a8422889b0fd454844238aaa09c462443db86ae0cea1dcc55504d2367a19cc033003e316a008c01106010cd61548f8d1f6206cc74342a9855206ec0da8e4485533da40e08e5885430a841548dfd037237ea154c1bb03863b32150ced91da2381a0ebd21f2475074687588ec839f06d40dd8e52812f341c04b8e17036e3bf204bc0970372382a03ec4bd03a201f40e784bd03a201f472141d1897a06fc0e081b51cad073e0dc8e40839b0c5c24a41af873e0fd41dc411b89da046a0b5c1cd011e0224046808b01323b4c762832f022a1eda08ec2f1132a31da08dc43105ee0d8a004c11b023a00220a2c2f1226904de21584171105047665c8786823702f41cc870702c103de20b8d8e801300243c640b5865e331c21140978376070c77a4009801202fc016831d0c3502562789048804315142a784b48033041c782400f807218c2004c00f001202f43c68555012e00646a28c7a80331c440108097046607040e18061011e022403f8019011a00ac045818b012a3dec7c08f5b1efe3b1c7ba81a904aa0d9c16080c9093e3c7c7be8303027e085c2da40218042025c1334095803200ac119818b00f9008601080bd017e4a0c04b808f011201fc046808b193e111c2b9845d0a2602d40dd8f951f5e3ca47d58ecf1eba3ea47d984a1012902d605e80bf08ba0a9c38f87150e761c6c3938725051e3d7a04bcd31026e327c05a407d8376070c0e08f66801f003c3c680bd1a6215d48ad9084801f003c03e80bf017a00849418cff097215c407b850e80fb003c8c280bf00fa144c7cd80bf0a2600ac0d592b5094a025a08bc5451b5103de3dd87070fb1024e75384891d65003e8c28093001e02f407b8827105a1ecc69882a50fa20a4400c802b03521cc40c88e5b036a391a07bc093001e05ac25280f7098a1ce405e802b1a620a940d4873b0e361ba472d40f7817a00ac40d881f0f6234c415287cd052206a472d4093801e05ac00c802b012e1294413879f0df21cc40c8809301f606d470d4097817e144c01581ab011e397c04680971cce12844114093894a1afc3f8407d805606ac05e82a900fa1e8441188350f6e129414a8e5a80fb00ac0d580bf011a144c03e8093012e12943cf882d052a1eca04bce5509b6399a049ce6909b63a3a03ec02b0356023c7458e2b1cbe2634126879e801f02f4007807d0af20aa203ec07d0126003c33d8096812702fc3f6407d812601f4007828d02d602f407b854d07de0aa408b8d310549045e047883d100a20c43fc83d707b60f6474c832f0fbe0e5c686881481ef12ec007867b088e024c41e88050732205421d8e84812f111c150407d80fa024e05f80bd08b211742bb809708220e4c0494097874e102c1f54093805a006490d407d82d638bc0478e2b0582022c70c836d0842127c0498339066a0d1403e92b681270db4927864a80fb15c40478e2b011237dc0168019068a0d1c713909b05f9003e0b58067011e022403f808d01161e3407b80970da6045c70c8df71c3e38bc715842106da0b040078625066a38cc1a392ad0646389a007c217084209f4327864d00fa18542fc85e1023e0474049800f0c51045e33e80f7093e0224014808d0116045c7028e3f1ce209f410b811b0c7e452487a8b210232393c09381292426385208dc08f24ea3a6208bc49f011e0234045836d07b2045c71e8e6d04fa085c183808b011e38f40468e6d0112380c31f914921ea2c8408c8e4b024e18440eb4117893e022404586230c7e43d408b811b1bf209f406a811e822f188c321858f20c20f641b68145011a022c71a80d50842041408b82950899046e24f8623226e0db40a28067017e01fc0458217012a44f40658e37192a46bc25c40f7893e023c044807f011a022c6ff8e8b1c7239a404b8e25012a3a3204bd1fd017e02f43914095827e0354160836707b210840d78623187618fc32190f52432418408f811b066a03fc0e781d1012a025c07b467d9a6219f43c987550dd30a443ad467d803200ac0c8867d0dd21c6a33ec08d0112391c0df867d1ce91ba6140871e85430a8440d4117811a022c71a8e1f1ce2188c08b811e8543317c41b416b8dd205ac15088308cf702f486d42a1811a39ac0478e9109b63a5c05f8e950732143a0b5c571088e022400c808d005605ac69881911c920a8433d820285430224700808d1cd607b4119870d037e39da0b5c49f026e00ac0d38e5d00324abc0468e6b036a05ac8a58d4a82d70234735816b011638ec0448e01017a07b431482a08dd34acc95c87350e5a131435f83990e4a206438a8e2901f61ba240cc0bd1a620582396c01900564ac4396473590321314260873490332064264872ca573206c2628738a56f1f7c19788049d2b02fc05e8459011638ec0478e9510094ad674b84a31cb94ace398801900564ac60d48e5d036a4abe0c88e48a55b02fc1a185129f370234735808f1d223a5c26d88311f36208a8b6c4f722d94aae2768494a217442c41c490b89de242a777c4ef05f63bba94ec0a904112e9616d88388e0f315c39f46938056) (ReplayFast.packedGroup 6 0x180c87c90610b82332c001810280f70f440924073812637d410e80b91d52083c0db81790eb9002e751821d01723aa410780931bea06dc0bc806100f63afc253836f00161dfc317862d0bd6001407d807280f7087405c8ea9041e024c6fa81b702f2027c75e84a50efe18ac30f8eb71d76095c7558d4b21f2170403d86ad16660c8c759425795da1b040138395231905de28085b2817301ac04f8b731d6e02e40bb8eb4817301ac04f8375017105de035809f02ee3aec1bb80b98172031a0bbc06b1d7a08740498df5013e002406383791d7e128410981770c55087610e8eac83ab136c0ea421d813e31ac6348d9d1d5d014684e81a8801b014482a400b894e1be4005800d0611067e1ba809f0c263af20bdc4ad096105de0a38ea2820706dc39b40b980123af2003c60721f2191c2e08303000e01e204fc1771d7a02e475481bb029605347518ea51d6209340bd8103013e418400285c700f105ee05c8ea902f63a8c0a78ebb029a3ac40cf821d1d69067e12681bb094a0f6431c8013033d05ee0a78ebb06da05ec75a421d863a2cca0bdc6e9018a0da475b82cb220105e60668177812637d2081c14b1d4613fc75240b98126040c75f8ea31bea05e405c411fa0c2171c03d41039d46047c0d3925104923ad4757814b029e05347528b291d763ac40818654823f05bc0bb8eab023e052c0a68ea51d623abc13e90111d563a9c756820303ca2422081c5e70bde4524323810302ca05bc0bb8ea71d5618a40f181e5186a3ab2081c1a924a2127c75a836d059d02e60a68eb1029e3aec0a58ea5043a06a40d38103093e092475f84ff06e2087c2f6829d017216a4066817a843b0534758814b1d4a047c0bb88431d55047e75182570492024c6fa811f02f23afc10e814b029e05bc35b8b291d76494424f8eb50caa0f641b685ef0c8e0c1a12bc1a7003a05bc82a821d1be9047e75e8df518d631a40a781c103863aec7538eaf1d5a42cc12a82530492095c7518eb1029630d47528b2903e613fc75585e70bda09f487a80b9023e335c75b91cb1d7d040e0d492511d6a069c124849f027a053c75d836d1d460f64081421d9d4e070475e4103820617bc32382ce82f33af459983df043a3aa40bc8ea287bf0dbc1ef421d894606ec751821d027a052c0a7814d1d4a3aec7588083049a068431686030c0e03348f585b102f718d47564179829e3aec1b88eaf16663af40bc817b0d5244dc16783df863a3ad2167c3d9060d05ee0a68eb1043e053c75d859f06e205e428185150a2e0fb47564179818a31ac634849f094206a40bc92811d6a05ec1ef82ce8c2f14940f98236853b0354041813d0539184e0368009018d17fe1c180ba89ab0e0c28640938bfe0c7c75a84d51d7a002403483271d720c948c490550126007475183d7035245f40fa83e712c517fe7578ea3063e3ad426a86171d623af40048069231241541928ea7012600740df8ead19e6404419381f503523afc75c83e71d7623441eb859f17b513567548ebd09aa3afc8c490551d4e01440da831f0c25135675484d51d5a1b4c75e81b9064e3ae41928eb3057a12941079055231200dc753809302ce17fa26ac4d50d35185e757825519e505f60be81e0858f0b1c5934501894a3af226ac2b71d5d0866181864509a9075610c81d50c2e1402167c5510a8631ac634849f09420b3c75a4707810a353a37cc1b91d791ba60a78eba8da70c7c75a467d83c6435233dc403080a2e6a327c283050e285a325cad3167e0a3c582463195fa2d9c1478b388c4b1894568829516251896149829115750f8e569829305222af21efc3e307be154a311cac3161918568168afc8c1f214c42d45f98af60fa2226c8511192038c4d14423874a02d21c8c03302f63b5c17e4299857a1b82094c299025208c4193842285330e4411882990ab246c4226445d870649442598033017511362aa82710c2a36641cc844c853304a41188422825315541188271073204a414c83910ab208c48dd8615089a18c2094c299007a15542ac823103c604a4138867b0192367c0e08fc30b86453c04d812701de1854311810d1b3104a62aa85590462078c138867b0c3a049c09480ef0c290e2e6f88dcb094e35220aec3d7022504a6640861d024e04a40ae8cf68673017417e42998c9617e40f983390aae156414c805d1a8d0a6632585f903e60ce414c845d0716323222ec525193207cc29c8c9718f2155c367853509b618943078c89096a1284410838f08b9189664c814b029a053c6378c851926167c2108bfe853308c41c885f90c4a078c064864f053118962aa855904e22cb431286148c9f192c118864f0cf715541388c808c9f0d1432585f903e60ce42aa82310682193c1a382711b21193e2aa82711b2903ce02980f286b3015c2ab8559058a0d622fcc2310bf1193601d92311945192e11881fb0bf3155483341a38aae156400e81a288bb155c27580c71632022462943918aaa08c413880230052117406382310722058222ec45d0aae36cc68b803d0bf2334c0118029005e14d429e855903c60314077812717fa04cc12e8d8d1902069c064809b1a6e17440d9824d22e6233a2fcc45d0462155413886150aae36cc68b85f90c633664311c2310aaa09c46cf81c10c4618960838cd28c47155c42684890646364230dc5551b8518562aa8271195d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc4b04239856a08e205ac47909ea02d226fc5830d8a1a843c681e509bd298e02a819094a30a14475411fa05e304c5f283f3177103fe085811f01fd006600c8e7e947b0fd49084a27811a41624f7c3d50f31000610780cd00022d62115c0cd038608ac35649bd9526110c5364995a22a30324c6d02d206e416a4b1c185136924b68078d3b1f61239e53c88cf87ea29a22f6c5ed10e91cb683187988e4f1cb439348c38cda00fc953488b89de222c5f8872a915f0294278908c913f0eac07548939f0a153443e42038112080a445c88b092907460e88a6891171ff40c4849a91132fc485641cb819a072a441c141027e3d222d9c5b310d521ce1b5915e90b721840718a1a90870e9c559483d90ee23ac0718a66906f08ec10140518a9e014241ad055065120b659a828116c1086e10d82171f2920ae13880508c630c8c18b8d0a8c4b189431848238a8a14f441148278a8a208e2a5855102f9208650e828511b9207e5ba8c029037159c86e44d5836e30c2259c4b309a9206621891ee902f0324939481584623692403c0391f851fee08488068ff30f4c3fd47a58afe1e923f8c4eb244518d60998634824704b409147ed8b2632841ca833f0166149a3d8c24504bd0f762b383dc8da3033436847a58aba362a3d0c2f11b690b36121911c85870b0c16683cc82eb01640ba4799827e49f23c7c5431b451d7607480e709011d6e16d83ff24e117f62028f2d08c5055e0ab8a8d1556458c2fe8aa902ae2a343cc8aab02ae2a3423185fd23462aa2341c6cd0bca11922fec75d1556055c546843f0eb62a7c2b285fd147a1a0c3c78d0c8eb71ec43f6475589d61a3a128c28f04a11cc64c4854321351a0e3d2875c8bfb055c546875b14e61e842fe8755155117f62fe8d31142117f6555875b14e61cc45538157151a10fc230867f206a467c54f86830bfa21cc840839f0fdb13f453147d982fa080a3aac157151a1d6c53983f90e622a043aa907a8eb7055c546875b0fb21e6455447d98eb60fc486447d18ada39423adc75b02ae2a343e886cd0bca459423047d18e621d542c347b383521adc23f84968b6f03ec2db479fa0f2354a398c1570f3e29cc54687b302ae1cc43e883090f3e29cc3d28a8d08c61a0c36385fd1aa62aa41328a1110e642041d28a808fa32a043cf8a730f4a055c546843908c21e7c5398157151a0a3433f9035232e2aaa3cfc157151a1afc55487990f3d1f3627582310da6488a3cfc6bf1552055c3988a8d155615748b1879e8f631ec443947b78ae233fc8598d428f631d740ab8a8d0f621ece21f8aaa8f630e7c0ab8a8d08021ec454b84610d021a0c32d85fd20e6420416b8a11102634c42778c868f63055c54684010f6228f43c986810cb631c484a828701c2038c52889af11ce10d4052911902751ec61cf8157151a10046988cf514211e960ab8a8d0f430fec43945b7852a08f42db479f9a22496a3ccc40510e51e4e20084628dbb13e436e8bb484a308f4128478f8522289a3c6cb690b051e1e2bb831120d1055e0ab8a3d02b636ba3c2c3110aee0e9c1f24781a0a6205c842415785561e043c28def02ae40f23aec6bf14e51d6e35f8aa88eab2a9c269892c8e9f0de45fe473b87fa481239cd04b15651cd616d90950bba122a398cb71135d1cb63968c2509f630a2396c4f709f2308a393cc27185a13d461547258aee0faa391c399083d1c7e1778d348e3713dc41588388d631ac428c42cf89f20b3a38ac431078d1c3623d91068e0f13248e9405180a2097a37cc2a31fdd1ad61138fe28c031ad430084aa8dd3101484846d3831a064427591d88a47148c2ce46bb8a9e0914121872b1a691216301848521063332354c2ef250d1a6e4728a6101c621c213ec4f723bd072e13e81ca8cef070424480790f320b8232ac369165d191635d87ea8c73125423e908c8247035c091463580a602a2207c6350c72103c2068be8881f18e42078a788c7310c452b842b0c7218d4322832f0836305c46184391881191620d8c028c7318d420d8c2a8c6b10ac31a8c1117fe22fc32286830d8e40cc31c464587e227bc31cc40d17c518d631c8635065e2a1a31cc42b1526445c6218a868c6b10c452b462f88762c02316cb75182d18ae2b38ab521b9073e0e78fcf1f2606cc75041cf839e399c0e08f72838b134c3a78227038918a616d848a85f30be46c0461f88f6464a309c31119fd181e278820a8c0700c400f80ea8bdb299407188e88b67296c07188de8b532e842d48403080a2e322d8d0cd17610df6047837d17f116a65d08bd3174210045ca459f88722f9a281cbc1087e2fb2280cbef23c23002258c4b1115e224c1f9889e89ff492c27f8ee7021a388a27fc10b0212383a258c4b10dc6222a258c3ff11110fb62a1855104b90f7e85c8479218d0c2611882b8859f130423a87a480e701ac03942cb842a1c1a163c2ed18350a76277844884af15042a1880a843b0b5c195869e833f13444b0417987ea42520bbc535137902e616b890e813f10cc1e4832324c9024e1418a2080f747c4606407382de0b1a005c41504e1000e001819f1d69000e00580b70005002e0498df5043a05e405c8ea9041e06dc0bb4003843a02e4754820f012637d40db81791d463abc005849f00e63afc75e80090b660db475d846b00f6000c758878f0ced000e0db824d162a) (ReplayFast.packedGroup 6 0x122a076d0ff1cc901a620180688183029434f813b0656449205cc4f1014a0822036c5b92526146a035c32f101d01a687f8fbe804f177484a402585ce1c52011c635026603ac07780db213d005e0d292028017009c05c8413004e009405c800b00d601a425f8265002e1bd437391fd0dde008c03683d71e3638740e08f2e80db002c05c84bf04ca005c01391fd0dde1b9c076802500d601a47308f6f03823f1a011c02500da01ac0348f6d1cba07047e0401781da002c05c84bf04ca009c8428571002e1c840608768802f02e4076800b210a150c0138023002e1f3c6c740c181da002c05c84bf04ca009c012806b00d2008c00b83b107ee03c4060815b00fa32fc3898ee8897f03b482980b881db1ca405c4027804e02e2012c0b9004a009e35f84be804b009400b80b90316064457580ed0f5a01ac03485bb08561e7465f80270dee1cbc39480c1012d009e05c80ed08561eb401280170322062c2dd8cbf0f3a009c036806b0e523c3477c84a51e21009e05c83f1004e162421b8b31097d009e05c83f10aaa03b4215802681870af416e40c1801601a415b84fe81731c3c2ad80b904da030c06084590a5d156e05c855b0ee612fc37987890fca1d84378874a8de7030c06084590f8d1bc61ff86eb8d0640b2372c3f920f506ce7c78e9b03663f122f8c1b71e5d14be005806d00d612fc3e3857b120a0acc6ba446d8332132429740ed802e0094076818a81730e6405c43a381521f3205cc5f1074602e40358069004a005c0c5823700f90e8e21787048173002c05c82b701da01ac034807c81db1eb400b80250d5e349205cc0ed0f5a01ac0348017004a1bc437983a30b3a13bc37580b887471bcc07685f1085e1b9423683a28de701ac0348017004a08dc0c58d048de301ac29e853504bd1bae035806903fa0cd22f8c2850ea111b601280170d5e1eb4034802301d6064427f84ef08d903b6076874a87471bc4035800b056a0962126cef51c1a06cc77640eda4d201ac03486f308221bac23480ed0fee03ec9358f2881db105c20883f100d601a481680ed049a03ec79481bb1c4509361f8902d082e104407680f981f63d12076c6cd0be21b1432d845f00da1f8c37d83a301f203b479e824d0df903e607c810e8747002c071815b0e1103b622f800b0046005c1d180ed1e111bf6005871d056a33ea37dc06d00d601a47948fa91cb23ebc07c810707470db41d146f38dfa1e5c37d86f316621bfc21b8ff10f7a1bda379c6f50df6134c005806b00d2056c3ab86f30f8a1f5c67c8d048faf1bec2b1822113051d5e005806b00d22d1c7a082b50ead1f16011801701d604da37ec6fd0f2f002c00b806909fe008c3e746f38f8a1bd41fa86f281db056c07647218e421f8c3cb800b00d6008c00b80fb1e5620343e7c15b01d519e68f28f00889738740d88e1a883306cc79342a7983210642a18d8e8017002c1cc8d2a80171c3c0358069047601f467c800b00d2030c036827104ce1ca42ba8329217a0a9a1ddd0f90b82040a1d1d087089619e489b866d06020e8c1dd47cb87b23caa3dec06d1a1635823bec367189518ce1fc879e8c0f029430345bb89de48ba157c633055d0a9e177839a816302c4904416187ea16ea005c00b0dd5009e3d6806d00d2009c00b83290726414424982fc801703040348023002e002c1d880f122b613fa005c761018201ac0b084170f960924153800b0efa3d02005c0c10f9609241538069001601ac3de810b1cfe093472c47cb9f3e1d2a3e3c06d00d61e3c48247c588060ff43f147bd85023cec14987bc8f2b0f0c91847578eae01b4035926f049a0f5c7d647578e3a3cec1eb8fee8e3b01b4035871c8e53105420e84be8e3b49bc7a340b983223412005c0b9001601ac034871d0476075a378c06b00d2341205cc7290f9e1d5c3ed86f1002e00940c892551a0244243e280b90f8d1d5e005806b00d20cd438e4729893e1bc42bf922700161ca4036806b12591ca6378800b00d61d5c14682590e521e523e1c47523151d5e27987570de240ec3ed4757893e48943784729801601ac381871c8de31f5c005859124da111a005c7db0de21ca4561800b0f8d1ca639484be8de31bc43e1875704e11f267a983d920291e860de8e608eaf1454061806d00d647f420e87cf0a2213e480b8fc9094a408a378c7c307e21e843e386f10ead1e860368b311a1610dc3d084130fad1e866b08ff10f9d1bc63e186f115a61f5a378c42f23fa1bc43e783f70f8a1e843e5907d08861f223e9c4750982122a3e1c7d307321f0a569c3fd0de11f0e3e98ad30fae1f0c3b94ad38ee61afc57f85888f870e543e1855d15a61f141ff858522ea1b1421b843f0f8e2cc46ab83231ac234d43e787cb098643fa569c55d15a645d421b843f0f8e10345984ad3880a1bc2561c3d1097d2af61fe90909577016c8cd4901a1ae26aa08ac4430876045448045458a9e15142a5855119b612ea55ac4ed05ee10c46b34aab85de4aaa06ec0dd22e11266842854109312aa621983ce901715042a1841b101506be07181ae93e327c42de89be954f11fc0b7849693b7410c4f183f513b52a7e0458ec2937b45544de8a7a8d6b134c35a4a978af60fac68585490aa216a2546c41708560f3a540d02b079916a683f8f70896316a425842e180ce0dbc89c4047876a011c1704a7387ea)) (q (ReplayFast.packedGroup 6 0x1e7e1ff884a8b4b002418685a48c63139c24d8631092d01ee3cf807b07f20a7a3cfc3ff07ea2f34265896089ff054c8de445d94660a0450e429f973a132c4ab407b9722132c4aa40738042139c409857922f21dcc23d925500121aec2ab857f053e01ec13880a708ba097c20f84b100e648b422984ff242a401a03dc38f02aa01ea14fc1630042139c409838f072a002435d807b0db20a7c3cf84e704622fc43a5479f89ce204c17a917903162a9c94c4797963e0fe459147738636065467f474797460fe45cb4713a12216fc362890d17151ba685a82068b4b00242d28d3500ba1bcc30282628b4b153c2d244af8a9e12ba339c0090936125c17d86fc8c0b139c3d945a58d6e098a257c541091d12b60048309a4b61c4c184448f8f66097a22ec47b0af2155c004923900e64832212c79711322e3a171c28114450b560ca83288223229c1ff888c81bf0b8c37a40218e1e0e6401082d50222117421280df0dd21b342f28917091e008422e80df05aa109408886e90d9a179448b896a88bb008408882d50986134422e8978881f103c3b984cb1059123e2658bf285ab0b5426184d112f2101442742d5884a101406f418f8066007c0c7411182220b52240c9f705062cfa06fc0df12ed109642684cb1165017e02f8425098613444bc811108bb47a44b6442585aa424436685e508ca2a22207c4c309a224aa1dec99517d50b564c384cb1839094e26884cb1529044626184d1131d037e2658c0480bf16c426584c30cf62132010c7fd0042017c06f811102aa03ba088c0df004205544a691470fde0b5408840df877a1c3a02fc70f072a017a03dc009018d017e387839900f6017c188904d07cd01ee387802104a60ef403d815501bd0ef6004893e84a70024186823109d6094c29e8243104e1f8a02fc07b00421c3c2bf8009083e0c74193838f061a0c8c19f925900e247448269259034a15e400483ef230212bc29d84b50b521484292888b031a017c16480ac81bf114c2bf841f0962063406f8901091226f47c7427392360a0c48340f79cfe07047c3407b80f609cc54680f7074e114a139c07b0e1e0e64191831708a60e9c39240df822242444808daf0d8a1344345848f1b0a027e142828b121101ee010870f00120e641ca830d013e1e14872807101be0f2c1e78aa90aa2166c12980ad228e06341e585510a9a2aa467087ef0e1e15e400482731306078402f831f096a149476582d500f61f943a789ea84e7069486a818084a709cc0d2929881bf00243878021061a0e54872807105c60bcc18b80df214a06944c140df80120bcc04f870f0f0a0e64240914701bd027e004870f00420c341ca85590af20c748728071013e12d485285210a4a094c1de859c84a715642a982530571027e3878323081a1fbc1f880090732153404f83cd05aa103a186c29f127d0b566ed915322e909ce118811783c21f8a088c93309a22a7206fc54f08e6153406f87ef0222045c03d87e50e8e25d454e4117a1221b342f28111022e096e8a9846081ef03dc1e5840d08a5045e08b825b074a169422184250ce61b1c3028abd04e621fa12dc96109a22f2a08bc96917d5008608b802100121c4a08bc0090e1e00841ca83990af215fc406894d04e2045c22e84ad21ca0fb44b382e305a9045e2bf880d04e215e4004825b022e0c343cf87f6944f0e64229402180421c3c4a7c009029a24fa04fc54d0e32027a010c57f04e215e44a7802104b9253e4068009061a15e42bf8271129e1fda4c1c5590b121bfa4b3c163129f1e7c12e494d874e1034633493f871e031a3fbcdcd0fed067e0cf88ef09a224b68fb8b9a91df25541fc895691430a0450d4889971635020cfd0bb07ea0ffc0cf480d8e1e0e3c40687fd20ae203421b831111121544010872509e60fc42df8e72911713ac3f14889901a15e42bf8009018e054c8ce480d901a1ff42bf84b11087107c13889bd200d203e26d8156901b0c442bc9181101a203c1f884f30afe09c4477828d105f2c5c739480f86220f9a406c3111fbe153448247ef8aba1fba3ffc94f09a22d9a3fec3990e1d1fde48e84d114711fbe2b087e597b613444b347e3840a298c10347db825208ca257c54d095e0fba3ebd28d07911f1e0ba83cc8f8b1f1443383fd14b11f161fa840310d11ef63de8bd5080a22823dec3f923e51eb61418b3c8f3f10cc2a886f305e61ffa3cec0e702e91e5e1fe83f511191e260d290a48ee724fc140894c8017039c005476996c627a45b347618af212dc852830f861e143a3aec29f018d1c3e2bf8b0e875b0eb4387468d88661a3239cc3a70e711d5e16b87518816210a39cc40b0e7101b627b806c818310d4060474f87f212fa3a5c1e1040d04ee5cc813a8017002c540472f8016289a395c00b153d1ca60058a968b53002c2d44175801605d2390c00b11151c7600588888e33002c3ae471380161d3a35dc00b0d750df6005837c8903002c240470f80163622384c00b23051c160058bfc8dff002c56b46fd80161ff22eac00b0ba91bee0058b6e8def002c76a46f5801648da379c00b1cf51bc600591c88ddf002c39546e7801620ba348c00b0e31177600587ee83eb002c0fa40c78016031a2ddc00b207900d600580348b13002c815455b801640c2297c6a10d2912fe21c879e85cf13c432b40f185b61d6c294852b0d22) (ReplayFast.packedGroup 6 0x31c7fa813d033e3e9425c80f7063e0cec7c38e7f1fda470c0f981bb06d63b6c7ea80c90595067e8e681a71faa00cc0b283411fda0dac0ea40f79fea14542d28fa51fd206d424485ae800300840c582a300be13ac929828f0afe09a41ca849f000203da0bdc2f300b20f3a000d0b51fba13ac0f185150dd21b4c8e6804f03ae000207bc02103160a8c02f84eb24a60a3c2bf82691fba0e5424f85151f0e06fc7ee81e30dd2082c8e686ab000300047d2405f872a017a03dcbbf0779017e0c580210afe19cc0c5800900be1c84018838f067a00842bf826901ee01ec1c7851280f700240c5838f00be1c84018833d004215fc134839901ee2fc40d5829f22ce192c03d831d06460ebc69a854107de10dc8ba860507c61b5a07bc7ff17e2155c1cc84eb0042127c23d910922f2073419283230a8a156c2a9857701ee14940bd81d70e563fec8018e831fc21df47d640f780421c7202fc18b004215fc339839900be15fc010826907320e442928219033e03dc8598ded0df108662bb8311101903de872849f0afe00841348515051e0a8c37c882f1fda3e1c18e8323064e0dac7f58fe901ee0b0424482188723062c26584f3073213ac1c8882f033e15dc18881170906463a417c28f105d0e461cc802110860fc41c8819e908715fc0108269031613ac10291cd1f76127c0f18515051e0a8c37c8fdd1f4a0c9c000c0011cfd132e1cc84eb0042132c0cf83111085132e28a84eb073200842bf82691096132c0f1828f05461be47ee8e7f1fea0c8c109822b1fd1212e0f18021040a47346f684b91f760c4418b831f0e56212a426d07514751d1e3a383ff23e9132e18f819509710f8e01083e3099624da425d00b1fc23fdc74182130455192e1518fad1fde402c25183e387c6192a423cbf1108b069c30946f980420a3c37c48439fbe12e424191cd0fc51e9685d892c8937157c3d242fb89ce0024219926705e20bec2a6849b0df9140e281843b1ec920d619d8457065120b627d815690572ecc1ff8c0e904f2bd41ff8adc8cf7027c46241118cf604423ffc547014e0c9469a418b831609cc26582968f2f4904516471393fe0a0c4cd418b831649543ff418b8732062a2c2caf907fe2b820c5c39500421ffc273910922f20b5c17a818b154e184c2d284f30b0a276c1418a190f2e288450f81571f9a28b22c2d15d0b0a1b14361865b206a1c4c53490e320e62f22389c7130b7e22241d0839f22a62ef2406c52521be12d23ffc27309a21ff6511828313550e46188857707d615342ad84bb003a0e4441a464f8c9e3de44cf428f8042189440684d10ffe1ff41478938901b008449b84d10c491ff64a384d116711fde145828513391f9616d8b508c2715dc30947a58ac2158c572433185ee0cc2374c6e904091ce6278869888a3114439c479f97ea10e45ed4773938a0a0c5604293852627a23b0c9b1051623a238ed0b30b4919ce13684ac8b4b0c5c25c44ff85d24aaa16ac2d519fd0a1e327899f050e0a0448484d3139d0cc621984ed156a4a1c07384fe852f26b41418a2484ab256c5cf8405112101ce5298157065e2a0a010c0210b4a09541988073026e0bc420b8c77075245fc3244073804201cc12a85a50ce613bc09b82f122fa45ac14b4673a4a60082198c42b028a008212ac07304aa451412a84d300e6008419884ef0a1f26c41418a28866301cc12a802108f6134c2d2849505ae29945578331062223441c6850e8663243c53a425580e609543d2430f8ec2062a14bc47b0af233fc18784b684ab008412a84ef04e509563f2802108f615e403980090ce61c7412a83f106620c4414b4331866225541fe884486630fd4201879e84ab15e43f28021102601742ab800905ca11ec3fb877305ae3f443fe833106820c64038825519fd1ff637f839d12664244362865b076e2482339c81300ba11ec0c580170ce6143a3fbc7e50042204c02e80211026002417286f30af2169412e814d0b751d8623d87608fdf036c91847e5804211ec7d082728ec306943b047c789de1c722d2c0730b4a1ece8a287a5925e131c495479f913a134c423479da05e134c395ca7311dd19ce23d8579154e005c1c18cfe8b4b00842d280731fa20e6a2d2c37506f22342039c39900e50bee00d82fb0ce613fe1758557001212542a685470a821f1a24dc0e724c9123e20684ff07d10c361ff83f5170101ce01084e70aae00242d2849b00e60bc493382eb0a9a151c2a0879d24c901ce039848f00f6126c01084e70aae002439582310e422fc40c481e1061a0e3c01882071e3a4972395c48f00e60a7c13984cb15161e942c286cd0bca1caa03dce7300f61e942c286c3206a055c4de85bf0dae440c858829114491cae4de84608c0b303c265897e893701cc2bf802109ce126c178863100f6114c42184e7092e11fc2a0879e8b4b01cc01084e70afe1814178926705d645dc2a685470a82002435d85570b4a20aa302c38f00e6058c3d9802101de002435d86050e421adc18682630e564912302c0730afe123c20f81630f66008414f90a90b4a150469a83250c0a09cc07784cb0d36384c0dd8ef88f67008427384970a8246a4039879f80121aec18681a904c5123e039857f0042002435d84e70af61e7c138848e8f3f15ec039802100121aec31886b7061a098a14fc5b109961e7c14f84051089))) (q (q (ReplayFast.packedGroup 6 0x453422e81af01f200042b185810d86199481a83a3155e0f744238a7487bb0f74541445d800211742b185810d9616e482f8a4288bb03e451f434981f212b20d7c3491c220d2425f834901f206bc78983e31df506be26580010ac61604362834908ba196c2bf826f11ae06bc0778a311466038c2088f0689970d2425f845d00020d242b185810d8a1a2c41c855b05ae1d442bf826f0512132c46e455b8ac61604362868b10720b5c3a8857f04de1b721a4c0f90ab600042b185810d8a1a2c3af86f901f21a8437181850cc219cc1f1864f0d0e00042b180f914d203b41a446738b021b1435089b10d2e2992330c0010ac61604362868b10720b5c22e857f04de1c0c33086728e0700042b185810d8a1a84343864e8cc300042b185810afe09bc22e86c50d1620e416b875109961982371c45d000215fc13788410e3a1b8c381864e8dc7158c371471d8ac61604362868b10720b5c3a884cb12451be651c8863000211742b185810d8a1a2c41c82d70ebe060c23b842f0d4215fc13786f9017228bc87f8a31226a1b762658a328c370e7463b44bf8c36218a22ec1630dba117407c80010c9e12fc8dc80010ac6160436286a114ca2a6434bc0ed0d0e294a25fc697237212fa36ec0010ac6160436685e50db91c0e2b185810d8a1a8434389288dbb1194493445d90c6000422e80010ac61604362868b0df21a8436e8a390d0e1c7236ec6dd147111762bf826f201210347a280fb146503e61cc816301f215fc137800108ba193c2ab8da10bf51bae07480e70df91176327800101f215fc137914300161bac22e8dc90afe402420f88471b5a1c0c83a46eb8afe03e48a1800b000209bc22e800101f215fc1379009083e211c6d6891d0e0628ea005c43301ee1c841788bf10312002a22ed009064645da07cc45d1c22117407c90c30002158c2c086c30cca15fc137878514de1bac3b48a888f0b21bc53e83dd1539117607c845d1b991b4e0de8b5888bb193c369845d0afe09bc3b480010ac6160436286a10d0e1bac52e80ed14951a0e34185808dc72484076891e8da7117400085630b021b14345883905ae36fa22ec0f908ba373230dc289107d117607c80010ac6160436186210da6117436e86e30afe09bc391861a8dbb158c00085810d8a1174350857f083e1b7443380ed0c9e1a1c43246dd8afe09bc39d46d38002158c2c086c50d1620e416b86d30dba193a371c4e304a22674647891a8dbb13ac37146d381f200042b185810d8640d42bf826f0c9e1b74369886d223e21e236ec6c3206a29b453c91530fe51b4e07d8cd50ea903e6000857f04de03e451c86dd0da603bc46b886314621df60718f0a8da700042b185810d8a1a2c37c84eb0da6058a36ec0010ac6160436280f91466196c36e81af91ae218c0d78a308dbb00042b185810d8a1a2c41c82d70df213ac3718a330dba28da07cc0010ac61604362868b0df215fc13780f91472158c2c086c50d161be435084770ebe20e40c182d701721c743b4c4110c37186c6cd85fa8e3b20e416b85631b7e28dc517875b14611be651c875f02f324740c2899e81f3158c07c8a3909d600042c086c50d42196c34588390d0e0b5c3718a33145e05e451846e3a4f6152463b40f990c615fc137800101f22d5451986dd948618ce21f86328daf2b5456c46d3a4f6102c6cd43a38746416c55746ab847a285a34bc5630b021b143458433226a0b5c41c855a8d0f225c23b910b0cef060c16b80b88ce7105c63b83a90682400c432832f10d5198620b8c7707520d048018a47065e29aa2d7c0c90b5d03c61ff80f08aef15942bb464b87821fba00bc483002d13fe23e84fe8c730ea440c404ba27e006c3da85950096013409d462580ce1982302c03d0ced0f7e27d83de8b5f01143434577899e1b7210bc4ed0c7105b610b816c89c70a0443040b98172138c34f455b953a283454c83e3147115165e181568693294c5178a0307c6295a143c01f0146016c8464219a34e01b4365419f8306225a0c5c1071ea5027e3128768800300043d980010042151410c88471076062c277809f02b61e7440982d70692067c1438a648693008410c818b0a8a211c277809f02b63f4440982d71076134c490892302ae249c48f8925065e0d222a2c00104e6134c287418b8002062c3d94287a12e07520c5c21900420a1c000822d03150a1e000828681bb166c2c98553245a0372265c4170e75030616b80c0897f2a3c53a84bf150512b651f82811451103e1718a3887df13dc40d43e389ee26321e7c1571476465455243af910e1cec5ad43a39bae055a0fdc1fb01550e462068784851f1fdc14788c885f7249c1ff8920851f0a0c46a409f851e0bec269809f09a623121b5c22d22f50cf61ff86e285f70004147876085973f2c487429f94ea0ff443a428f80020864010822d03161eca10cc0010e1d07565e283b6836b0a2447b419f8ac2158c573418b97e211ec27781a7039a12e202fca3d14e90006000818b071e017c289925a80bf000402f819f05f6103a0cfc18b004215fc339839902c5045e20688ca81ef0bc48bb4001872a062c02f80210afe000421980f721ca09b403884ad054503de275869680030e5402f818b09d6494c0008231022e00741d14001871e0e5402f818b09d6494c24f81e30a2a00842bf800904d20a3c15180010a4a) (ReplayFast.packedGroup 6 0x158c3ce87a10002160c36585d90b7213bc0ab80011a861d9c2e687648f6701cc54187f5155d1e8e2778557243a151c7d047a18f3a158c00081570b061b2c28787970b72417a3ced17900161e743cfd18724b51e768bc80010f0f055c8b486cb0f2e0a5c2ec82408f0b139c2ab921d0a8e3b5a049c09313510f7e6ea8a150b022d7482f4161801605848bb86d90fe20a3a0b0c1611426058449781570ac600043c284ef1a8601cc550819907be2aba3c2c76102c3058446989191406055c3c28a09065e0bd48358a0e8dbf15fc27b826d0dbd1d9682f8aa482c3055c0b087650b9a1e1c8be88e48f0f0a148be8a248ecb00043c342f589de350a0b0c76502ae00042b187870b9a05844728d4309de23248b688ec82c30b5c0ab80010b061b14350816105160bd43ce8d4309de0dac4d2479d949e26b4277929d154a072427b904714fd1e1e2b185830d9616e482f89328ecb1d940ab892111b617342778d4314c11e16145899a8edb2184142883e8ed72314142891a8ed3269c14588de8ecb0bc468187648ecf2a841208aae8ecb0bc407b87670cf645f43b24767a1c2266a3b2c1570ec2173414b47578e92100c46d474990a20a2c41f472b8516268238ec1e125391c2e2e689c68e0f100c45f45fd887617f2381c3fb22451be616d89e48dc716f44dc46dd811a022441b46878d0e279a36bc8c712a6026448a46bd9a3639740d88e7684f319c4350827922dd1ad64af8ba9099e2ee20fdc05503f509e613c90468d2f1a5c47d83a511f914be3d1852f0e0d173694485cd0e0d1ac64a28943252a250233bc677170d1aae6058ba88d2f0e841cf88fe8adb15b4574856b160515b62b6856f17b91a1e42a885907fa278a33cc72b12fa25941f9895e8cef0fcc5c14673844a1e32334c32f16f519965e783fd1155198621a88ae82d720c438587bb0e921f7c0b5880480bf017c907462d815604ea30dccdf1871156e2ad8baf1759156e5dd8f19176d140e281855a8c03130446045f7a1f62fd21dec3bd0745167e2298537200d079e0f38f96877b0ef428184c1177e1e7a281c50317f610e45ef43bd8ab613041de455b8a06303a29bcb750c5a207c21c8be88033006479d418b9e22062c74e43e3a03a0f8c7ec43ad9ed60eb401a45339c1206c470545319ea2041c78745018376069c7e244cb9f5a042c79444bf897e128c2529000897f3ea42508fb2895712ac68a8e4d036e3e0a255cf9d0f423dba245cf8f1fca06f474d445d88ba06dc33c445d9df2041c795430998ae0c221f1c4db20450f768128fdb09b6407a1d7c4f70d610e8e1d183ae879f254c1978972875f2f4460a84430a010e8e8f0859f0a010d268008fb3094a403a19ec43f0aed0b6630085188527157c2ae882a8183421c87180e101810a260468089041109be1d3871484a311dc5b586770ebd090623c84fb095504765bc83f916ed046619e8a5907f2297207cc477091644cc299406b852a3c52005c15700d6002c42f406b801603e4201811900d62b2414488f080d7046407c840507fa002c0358251023a06d4120425195962b3c0dac42b028901ae08c80f9080a0ff4005800100d60474120875105ae25348b38b6b0369090614488f4823b0ff414488f280d72b2c5678ad10ea219bc4a682d7158e1b5c0358acc823303e420181190016281208cc0f900160ff42198119028a281a08cc0f90866000400583fd080a046408e875105ae28349478a14823b0ff4503411995e62b8c4a6913524022bd2005c00b0c9d027e16d806a8017027c00584be813f002c07c84031be6027c07c83fd0016046412084ef023909062b180010b061b1434586690ea20b5c41c8e108233027c07c83fd023210ac0a28a328233027c07c83fd0002158c128409f81f21014470800b8ac603e41f880010afe09ac04f85830d8640d408c800b0f8a21e43f9905b086e13cc27d878710e108fe43383ff10d9002e2b180010b061b0c81a8433047e1bb4120886f001621d41498878848300042c186c50d4219c41f8847716d6411416b81830ea22acc05c8869075221ac1a088650eca0cbc1ea8f3e847f158c2c186c50d160fc48a383a7078e0bc416b883910dd046604f80f9080604644504235880a100c52e411981f20ff41f88433023206bc21981450eda0bc409b8c7701d215342ea8187053906be0a29146823310cc07c83fd0ac600042c186c50d1615fc1358127035e0e4c1cc81190ea2253416b8839153a3ddc3bd8a228233158c000811914de08f411a41198ac600042c186c50ce229bc52387670ed611dc11a8b6b208a14c4120823f05ae012416c8c770a6e0ea453585f706820cbc81f81191e7d06be20285630b061b1434583f1228e0e9c1e382d710722a2204fc86301f2100c51880f9080a0ff42bf826b0ac60004219809f04de0e642c186cb0bb205140d78948813f1aac2b1800106920e642c182350d8640d404f8b64869303e42028a36835f051441d81af0e0e2d5a137c14516a9094651c8a330eae2daa11ac5830d8a11dc5b586bd05ae186a07cc157046a03e414089fe846b03e450041af8856105c0a283ae81f303e41a4845d07c621e207cc0f90afe09bc22e83a3035e08d435a9151035f11741d183e3035e00042b185810d96176449987070002158c2c086c30c4240d41e7884714f2094451643a381f2)) (q (ReplayFast.packedGroup 6 0x269a06fc551048609143eb83c901be03aa1f6c14f07da241231cc6030c711c1e66883408dff103406f80e905e64992375ca5114551b7e4d9828314550c3641c8156823b0c3408e46b18886493234acf7702ad1a1e22983dc8c1f02843074665818a144a2eac2a507d912be34a86db095d080e046820281bf037c2ea464ba13e227c163461f80d6002a2a2d1c7100d137e59d828313e501ae000854509be0bb403681550a8a10d403584f10d3e0d8c3e0406b8a8a0e54036854502b6137c337914700d6055a26fc06d0a8a10d464181550de105d631d8174847f491c384406b8f2e143c26f861f00d61c4a11ac235047d15162a280ec8c7700cc7a54633831a03b22d8c57f090e2c3a036c001053a0a3c8d386cb0b6213c40ab806d1bd20e542d8462da16e417c3b0461fa34e1b2c2dc905f139d137e8d386c50d16055c23b875f0a1e157427b84de8bfb2a0c5328a8f07fe245a2d9c40508c916c6000851f0a8b060c6ea85448ab7060c2a240f781ee492228fc0ed1ad1108e22184228a3713cc92d44af976a0f4c6ac4491934a0a2c46e402587520092247c80b213512361d3848e8047014c01143f9824e16ca196d28104c50bd694b87128563228c5eb40ed81da014454e893314ae134415882f5152603c45348879080a161c36286cd0d161794230815710720b5c6df89bc85eb056c158c0ed053b23b41428a2c84b719941fc8405113503b6000825b01da0a7417a832d02ae0ac48d386c50d1620e416b86cb0b72417c5478dbf0c6629d2158d1a70d9616e4158905f14a50cb6076825b02b60a7217ac0ed04b6469c19686ca853b469c36585b902ae0a748d382f50d951046512828511c90cb617a81568563417c15842f589d60ae611890ab09190ac654780f114c90a760ab905f1bd1096e00080ed00a2469c36585b9149a0a7412d815720be2a643f88755220a29f4872832f06590a76028829d151204448f48a7c853b056c12dc0511ba1094e82f815681db03b43cb41618ebe055a076c0ed02c2094c158829d0042469c36685e504b6249c492843b10821014230425b8042469c362868b04b50ac6010829d13520ac42198851080a055c8d386c50d16157441c82d7226a269421f91748563008417a429d82b60a3a076c25302c201440768021234e1b1434582b104b71dc40ab40ed804215744d089a301da100c428425380a21ff20b0c001053a094c0b0825b124e253449186e51249096e02887fd04b626d46ea82b884b7014412d855d05721ff212dc16104a60a748d389a90d9a17942bf894d0d0e096a17ac9a90e9217f44d3429d84a6014414e8929123e249c0788920853b094c028829d153a29a452b80f115250a7602882530aba1ff415c8051234e1b14345855d1342268c3ad82db089e1242129c25305390ac68d386c50d1624a4490891f174a055a129c2530afe0bd4136815b12c626d405682b11d910bd612980511539094e0b082f502b6094c2ae805105722402129c15b082e1d242bf826d00a225341298f8907fa2692129c25318410bd602882f487bf0c44208872485eb056c8d386c50d1615741ef89ab05ea1cac46d875701d90f7e8d386c50d162404653828b11b60b6c46c42f59b0a233424842b983de055a158c8ed0132295a14ec15b0cf5094e39d89a482c301440b082531252130c495416182c209ca149c26d057105863c3871281bb00740d5405180a20bd4149405181ba05842bf80510527037432740519f4215042ab805085130a0451741af96fe41cc5c240f780a61c72028c27100a103760b086df01ee11ec8be861f1a863e842cd859305ca0bc42bc847b0aae320c37f86f30c96037431640f78dbe06bc17880f709de0a2414e40f78dbe056c0d782f11b7e451c0d780f7000212ba12ac54d0dd649920d7c6df000206bc3ce82b104421e8c12a86df035e1e7415887a3044200042c386cb0b720a4a158c6b1035d0a4e28f85870d9616e436286710a361ecc54741af82c20a4c0d782b1046e139c1ef42938dbe0584000857f0526156c0ad84b1095d156e76b91a90352153c2a08262852706bc0b0855b046d095614985b104aa1c1c3c6455b8af63b5c8d481a9245506be36f815b024e00042bf81af083e12c425782ab22ee46a40d48fe71f8e3e44623863b1dbd06be36f815b000218c40d784ae8a37156c28d8a6480a315342a380508e0f156c27c84f50e0d1b7e0b086df051e13bc6a18fa10a9e150423f81a9221e098a36fc28f0d6313bc0bf82048c1f10cc00d80e9027512be3cb8825095d16167798f03037a385a2b1c557127a125a257c7670a1d0f7e2578496835f16c42af82550afe183c139879709f219ca0b0c1610002158c2c2800b01ee056c5088a13035e0f7a2c2c5630eca1b7c27786b100021e143d085851a86469c41386cb09f244a23d0c5630d621d943c280010b0e1b2c2dc815720be28523c2cadf160e2b6c57b8b0b1f9a2bba3b2c00b0f3a1b7e2b187128d6305840ad800a8ac71d943c286b101ee13bc2b1892e8d63002c3c286df0eca13bc3d085638002158c2c186cb0b7214546a186b08f431e744ae8991133225444b88fcd12f51e768bc879e8d6324ac358884912651e163b282728ecf055c94a82968dbf1d9c3b280010016055c49986df125d0a76219829d0dd6358a3b3c78502c106be21981ae8ecb) (ReplayFast.packedGroup 6 0x3e9c06180fd1cb200fc15482d10b8244443cc821e85a3396407e8079102e075c19a91bf1d9d0aa60ff8fa701fa049c2d7829982663b3a0ffc0fd06460c9418b8fad1cb23ea479483d708ae3eac0a587eb1d9e190c9519061026304c40ff422f818603ba10fcddf1eb9057e8bf8e588283050445a88b68283130c30040c38282030c7d5815f1f4e0afc1d880fd07a244d409c8ecf008a0d1c16e86370b5643b42e587eb102e3ea418f8e5882bf03f422992151f5d030e06190e48283115c06183171f523eac1608fb107863eb41e283b101fa00040a0839b06ee0de47d78fb307a61b841d98408828334dc69c81410a4216720a0cfb120a612e425f80011545030e69c80c302823ea40af8375004a1c541d380bb1fa2150c22283a70f1e04947d7821b8a6e187c03d41ff8f323d720a0c0c31a7205040afc35b0d31052e117881682833eb407e8fa70e2a0e9c09281231f5e3d7479483d50e5a1fe2061c345076203f469c8327078639647d3803f063a3ea406185ab0b96205c9048ecf019a07fc7cc40fd86ae3964265814b1d9e0d5c72c80c900c20204238814102be03f409e814d1f5e3e94794831d06463ec47d4875b1f4e0f6415e8301226e191c89e85cb043e084410d88071f663e6430b82a88283052c76783571cb200e418e83231f6200240a08515071e0a6429287051f32075c7d2821116b2078c10ec1e903e2087214cc3951f4e3ea47d8812702963b3c1ab8e59007203247d982990c7e191c8a785cb013a026c403834703c60aa47d582cd031e0d020a0c3231f4e0c747d482bd1f62049c238814b1d9e0d5c72c82e105a23e640a08f5d025a13fc77b42e182963b3c1ab8e59007203242e085c321da453c370809d1f660d141bc839a828300247d4814b1d9e0d5c72c80c9010208ec87481551f4a1c240a08fb3097e087c1704357864e0d5c8bf8ef681b703bc07580db078d052e0a581331dee136472c84ff820e3ca226cc14b02663bdc19383579f5a0424794414ba20a39640a5815f08e2132a0a5d1051cb201849518fa71a7204f40a5814f029a3d747d78fa51e52020c0838ef703fe18d47cc834506ae03341088fab057e0da447c865489ab105c07741758d9e05d21c4c3271f590dee69b8d390b390ba624f800109b10b4626a8806847f0cec7d5421d9ed2076c7ca41f3998633042ce412188ee0872059c5f70a8e13bc17784948063029421a80b3024200c400f82e90d3e11c41688ceb0275048605980a509de155c1c4905121ee3c72059c0b319be1e7427f91008167048421a84ef0166158a090c08f0f3902ce21a855709de05548c481210e6608c42ce82b7018e08fc29f854703b20cdc059844706f612d438c4121814a10d427781f302411e76177869e8243155c090859c8f1b482c2ce47879302403a3c2c56709ee449a3b3ccc50c3e20f220cc41909551c761fb83f310d9129e2af87c3213109ae00e927e800f15fc010806b04d500161b784a7000e33b40098005254e0c0a38cc0010e4d1bde498898b13651bd6000903a8da7100438e46779026175618c87b68b9f060c076454f852a1f42291c4d30ce5141e0008e8088fb00048d243c187a60f647a943a984ce15d4138432d8a82153c196922085a7139c16943558cee2df2169c2d306810b3669a847d0681096e10781b11ab505e60bc8a38841b0004016c61f0af200b20d2c05d00ae4922016c1a509d600b42198559041a161c362868b061a0b5c5af83cc841b13ac219855907e247ec55488810a920b5c90e87bd251e096a0d2c395090e0634076864e805b039c07483950c3e1564243857f005a0f040d28271041a1fb416686f703c2365c0ab420d8afe121c30f8395005a0f040d282710ab203a42198da1059a148c0c8820d1f1a3f8c74381bd246908360749054834b039c2ac86d30a0e0d52016c3950c3e10cc243857f005a0f1c2a481a501da1d540c641a588660f1c1d480e904e21e3c0d286f5017a1752016c0e701d20e5430f8559090e15fc1df820d0da609c43f682cd005a1c648db8034805b00b42e746d381ce156407686cf0fda05d2106c5590c3e039c1df8395090e15fc283835504e2121c2e780330c76078407484330ab2145482a80a70a463a1c7fc8fd71f1a3f8c01f820d03ca1b4a2e7c5cf082e450a2e7c0e701d21bcc01a81a521950d5607686cf02ea18ec3ae8f1c80f70d5403d8bda869f0b6c6c9818324b620543f884f3039202448ef85cf069d1af61f9862b887e18aa2fbc5570ecd004688890ed07b20db40088d7086ab01ec2fb435386a60d5220cc4190f0a1e1c0d886bd07ae38723c3ce4907ae386a3c2cd1b037a06dc6904771821a34240858ee28ecb3e3c7f281b11f8910663b283d71e3e1064710445d87b23a6a0dcceff1cde041c799418b812e062c22e8109021a38840dc8e1c88bb117473081b91cf1062e0c58109021a38c21e5c60907951d9e27690408ecb1af47bf476185ee4a1a3adcfa906da3eba3abc021207517b62f681d109f21a6a3a4c98103b11cee224854d18ed11fe23f86ee8e570bc412a84948b13106c849447f83521c6a224c4ef08fe061c224454d8a9a3bbc2c447258c06338238ec9172112421a38dc57b0f61175e279917a8b03160436585b9252916a624a849700ba16a210ec71b043a175a381cac521121c0a1e4c925030a)))) (q (q (q (ReplayFast.packedGroup 6 0x52c2c081568297052c1c99146829719bc1c98234827f131c26688711fa221ba09cd00d092d04c62bd9228825b155c386412b98422462092d10d1539048627b812082470fec21f91e2820b10cc0a240fda25a0bdc08d825481af038c50240738a1e2abc0398a6501ae03f42798695020a0b5c487917b14e903f65578001234e1b0c81a8a2915061bd49488291151e28fc0ad80fc820b2abc06b84ef10261a5207ec8e9155e15740398a6515063d6443a40d78e1e035c5478a9900e6299443a8069240d035e06b800100e629941ff8a990b0e1b14350868b01e2294c0ab84770ebe20e40c182d71e2602e48a640d780e629941ff845f153201ac01085870d9a17942fe8aae80e737a455780d7153210cc039814514e901ce0398a8f0a1e44ec41d869481e70b5c18640d780e62a3c06b8a7510ea10142d885870d9a179423184371b7e0e4416b8cb31541035e0398a8f0e9e2a0a039c073053e035c54c875105ae2abc2ae80e582ae00045b540d7836a0a7c039c0d7155e15740398a990c3e008425680ed033e055a039caaf21221b1435080d702ae01cc85c8aa11076143a06bcde9155e00048d386c50d421a2c2ae815701ae2a643af825123cd035e018850e81a713dc6ae40d183320052061c15703de2102060c4e310c502260448860816f442423d8579062e12d2058c3a1018102460668b11007a1712045c0a1040d0226148875680ff2c3c03f818d04e23e3203fd14d02f201fc113915080ff43c4587914d238244348d2815680ab107c022c4b11bc9004e35f8013004202244984013808a024400a824900ce3a1c04480131dba02dc7eb4045812201e403f871b0af6015437e87c721521bcc12f40138112019c74380910c2601e403f80150492121c0b891d508fe3b747fc8039100e473c69985c10b863f8c80290f90b16083c0d0819b00260b7c1a282cd06761b0402240898122019c0eb807f0e3615ec931825f04b21f1c35d823880ff024400a824900ce0f44045808d00fe022404780091dba3a1c7eb90051ec2032410a80b11e8a403c09f80d510e502de2828806816302fc04886130a25024603c83d102de024424f8311108a0924058808b011e00248028fff1ec249d43219061020a3d12058c557012211ec03c816f108a019c05392390dde44241b540918d6e01e631886a900a21afc36f86bf0d5201440338bf11a063e8416b847308f62a8c0d480b1012201e44c9899712a60f3c27a894b09b902c62778bf11f4211ec0d48051154640e41048221039201e44c9899722c213d435086b30a3901e6393850b039d019e19291890d52340c35f80510dbd010600582691546188c0204047805200bc39440459a760d22020cb6d1fe500560338047016e3eb40228ef70162396401d8067002a3eac07e8d371a720afc1da83751f6218147b480410b86205c03c82d11d9e075c02a82c903f6074c1b04041808a3bdc05b8fad076a03f40588e59002a3eac15f803b1f6218147b4858b0bc60b741a283471d9e42d4093812f0082039205bc31d00cd02c618f80679f523ca403380b107ae0e22058cf29002a3eac7d487eb008a3bdc07e864320c204043cc929f04923d748c88fa480cf3ca47d480151f56011477b80fd1cb200ec05880670fd502c67948fa907a20f641eb8faf1f5a11a4229409d80022612033c6430c8e41842e580b1247d011e18b8fa68083034c7ae4015802a0c747d480411f4e011477b80fd06fa1bec7d7875b1eba3ca41ec80d31ae217bc323866c80830c8c00ac01521a63b3a00ac0151cb203f47d6906d1f52205c2e3858d0b86162c2e090ed065602747d780451dee115c0928fa707a20ed415e866d060a1024023836f0986129a00ad06d1f5a0c947d38fb11e523ea415e80451dee0ed40338041010203f406883d701863ebc0a780d70cda0c1405b84bf247e005439785e70bde3e542c585ad02d2011c868840881af18fc2f1812b01c9030e3fd90630ff1027672c80c91f56011477b8e59007603f406192090b8243b422b8fad013a3e9a061cd371a720d4a04ec7f906763ea2022cf2903fe3e9c04e8fad008a030c07e80f301ae3d748bf8e59007e0b442e0911113de04c2079c0c30262048c7ae809d1f5a030c22f80fd07aa27bc2f790610b5a171c20383b102be011407e881701e63b3a04ec0c309aa011614c80451f4e049c061812d1eba3ca407e813f08d611c47d78fad13de179c87a92790842115c7d54045808a03240af4045818601142388fac808b3ca402283d51f5e11ac061404581860114093814b0c86174c09c809d1f520d141a3823e829703f48308799025a3d7209cc7f9026311ac7d740c39a6e34e409883531f6204c41b9839b02723b3c117812703fe3e9c07e833b1f520af40618fad064e396440b861d0b82078c87686e11f66149410e8f98818704c419d83f120a6030c8d683e68187030c258413982620dcc029836102720dea098cf291f5607fc7d38fb102623eb410f8053009a01647678e591ed20cd42448d32826307fc7d380fd064e0c7472c8fa906ce0aa40a587eb11863b3c32181d7066a418409891be85530c747d483d107b2114c7d7421f843e0f441f880c320a612c210fcf291f5603f410f831f1f521fac32190610f323d7409680fd063e3ea43f5864320c21e647ae80c31bbd087e7948fab03fe) (ReplayFast.packedGroup 6 0x123c82982570112424c48c80fb056e056c79b80270112246407d892112663d4c35e819b0a2e24ba097c60919cd00de8498918801f414c139808904ae424c2aa82ab05660adc0aa815b006e0cd40f1812719ca3d2479b8211025e3c848c48e2d0372003c76041b984020b22097c21119ca049c04482611d824414099812f059207e47168f17039606e201bc3d1024e02240c683351e423d2479b844f042209847609105025e02ac7168f17006e0334041888315720d9421e84551ea10cd607d891884e7155419a809504e504ae0c68ee91de203ec095425784ae432449141c7898a071a026c0ef009a192a126c2b70499035e42f80d711a50cd629f9084849b09342554257a192095c1a18a70861b06b403e43098c760bde19c8648855b44148c4820a84af432424f9093035a414c15982ad14ea29e48429093140e06640448a1d052a3edc7da84c514de0e6412b802708022962156ca792126281c236829514390a7e6d98b2c809f441402787cc83d70fec55b40f99fa6055a06dd1470f8a03e406d83f10856429c48540db87e20a7c06d808907fa05b60ad915681f303e443783fd14dd03e60ab81eb03c61f14184842b05ee11dc30f824907e20004186855d234e13dc8d291ed0d8a1b0c37a868b0d4203e40a482ad02da4a2a186ca7907fa03020f5c2f7061a07ac3cb430d85ee26941fe8857242e2172184c2f7000244ac3de42f7a28e0bbe2bf8399043d0b8621c89028283050445d88b3099a2a8a126c24d0ee20b84084844a849b093429981bd036e3baa170c77119350896112822713a50b7e91e909a85b30fec67a42d582ae00043af42d18ebe0e5c2e742cd8042160a154c00122550a7e44980508533089c23e425f852a15a212dc92101c623120cdc43f1232066c490839f19e902460de8090808f006c023425981c61b4a11fc14d07d908e62668518846b120c3c4422f893615b210fc0731559087626482d8842b1d44246420985aa45f20ffc03d0776096a0fdc021234d079e0f3879e83df006c118835f0e95079e18484ef221209b418b87b682f3024c8388179151e009c0c481c984da0c220c4c02702f22a3c8388189004e2a44010809320e205e4547823109d61ddc390801b20aa0764485835f02fe31d20c4ca89072a0722013c09320e205e454784eb1a620e5435f8a0b0112292c53680fb03122a2c1a184fd0cee055c1f88a5d1512009c1a741899416249c049907102f22a3c118849f033206b47978f27098a06fc0e18a891e3638740c4905483430a34149417982ae05e48388d31152200048958a9282f3249c50581a1152205e454485cd1516024c277925302f22a240d08a9114161734545847b012613bc24a82d725121b1432d884714ba29b408c90728343024c0bc8a8909de249c0d085711026175484241a19516079c52581a11415079e04981791512249c2778a0b0a2a2fc40f38813151606ac27a81990992142c7e741e782f20bbc54441799416079c536856f02f207ba0d0c1a10a5d07be5498a21052a0eba0f3d07100d61afc54841d38cb619c4058419f8d7e067a0e7c1e70c1507260ab847715222a4c2e78506836b0e9c37f41a1865e29ea0bcc4cf124d05a679c8e7d020e3c0a0afc34309ce1754884413f833206b400a413789f2131c898410590fa014205ac4e70e5502260448875016a04dc43b80c1020a21ba09bc13713be02d209bc0b5026e123c43741379082022443a8879026e21c49198576826f13f405ac841011221d405a8863044e21e409b88770296468209bc6bf02be05a205ac879026e05e4433813710d60e840448875027e219443c86bf23fa48cc43880b502ad04de09b8877046a056c3b64137826e068443c88410d7e05a48fe841d217a21c42ba885f033206b47e341378342022443a887910821afc264813702d10686044887510ee06842698840834321e443b808910ea034c0ab413f90f204fc1c98168827f1afc1a2808910ea21dc060813f10dd066e1cc81798d7e05a2044c08910f20e640cd8168811321e40d0819b011221dc060886f0732495490a914702f10226432848f011106863988877018221bc1cc82f72212000443891690d8640d40d08879242a16840ab41a190f2066e37686bf10ee030443784e70732066c11a872b0ed9067e138801283371afc43b90910d9a17941cc846510d905a6433886d10d21c741cf8169033621bc0cf90fd076d067e16d839510c9066e43484e72366196c83982d7102621c40ab84fb0c5505e64388001105a35b20b4c87510ce21a438e886d029618aa0afd0bd07521642061c2db08ea13043e987350d1612ba060c0c102ae11dc061887510f2141c0c1839501d9030e266857f02ae030423b88790186141c0c1821909e203b209bd1fd10e1030e43b855d01862142044c86f1082057c43884c5068a055c27d816910ee04dc30f808910c505a60af887102ae13ec43784750d7e21a4211886a82bf2104437815f09a221dc2b88343213647f435f83f110ce21b443490fd1d11057e43780c1068a04dc27e91fd0d7e219c4368869242a1c748458e88826f21dc076855d0ab5041609b81050ed904de37688690ac20bc400081370e762104428815f0ce504de434856110da451c34140db85e210ac09b841700b2036a0afc879029713dc0ab413f90ca04fc7e888710abe)) (q (ReplayFast.packedGroup 6 0x36fc3a8816280df1034023866f0b2a44d4890807105464324645853f074e429c633879b0a260c6c92d8748808f0e9c023804f081a01bc2bd90a280df44d408b8dbf0b2a32b44a6848480b310c4143404f808e013c65683a7025a15ec2ac82f1042a0cb2027c5950289013631d9248808f090c023804f081a0132027c3a709e2028c17c8059249101361d387d70b3610cc0d288cb093a03da023c047009a102c21580de809b090c023804d036a058a026c54b0e72090c026804f0d1e208c0c8929c809f011c0278243048a00d42cd806f01d64194161823f08b23552037c047048606d2027c04d0486091402380350a961ce42bd82b70c76013c2cd81b5074e156407583cd0db21f62027c2430a9615ec1d3855902fa1f8a026c4ef008e091412182eb0069011e023840d017e02f41d384590bf1011e2a582450ab2318c215859d121613ac3e782450a9615ec1d3855902ea1b7201bc57b0aae0c44104917b008e08d437780bd22260f9a00dc06b0221003e6578cb10b39000e1a19053056e006c001804f0d72424c0269055003a06ac12b800f0006022400680372312013c3b283d1063e035c3e4404fa126013403e806f20aa00740d5825700060034044803707a2003c18f804f098a114c03d9012809f414c849804d20aa00740d5825700060034044803700fa013c1e8800f08a6140c15b876480fb0134273807c80df095c001800d011200dc03780fb1ea501f68c4893480df0134037804f809e0632037c257000600340448037009a441400790930fe230847c8404d80de0034001801b001e095c1e89053212601340d683090d720e6c352837506520b5c0579231049a01f4097906f077a06ca03ec8a7115a22c416788a8809b424c0d6806f009a08dc007807d01860222026d0850a8214fc037800d0006006c0078257212613bc7d08bf10cae12546d680dd062e1ae4352812b025e21ec45688b11152066427c804c825f0fcc4478895087e3462095c12b026a04bc1e09020826b1174716412f83761f2c280412ba02a3ef40dd8e9281bb003406e813501dd035e1d184c90a05030e00690931b5a1c5c59680dc80df0224849800d00de421429f81ad01ba03bc09a8c7e80df003400d800f04ae0f448299093061201bc01980c280df414c00d800d00de095c1e883092126003c17e801d018706ac15b807c80df424c12b83d1001a192482781b902550036006812f00dd00360069093001e030c8428571061a0adc82940c380de10cc0618609078e124c4e440c380de04bc31d801b00ba0d0c0c8816f02e2059403784330aaa06340f18257024e000c00790850a7e05dc3aa865103fa0c9415086b90a160f441a080c301ae0f747ed8e9f1f4618f206bc3d11379030e1de8e6280df01bc8c4806f0186421429f80d7212642142b88dad0257022406ec00f20a60adc0c540d78c220f1424986568187095c1e88725018501be12b806f0796180c8bf83d101870d0c324406f800601bc007825707a2424c19281b90eda05e44de83fb036502b621f82e080df095c1e88453000711bc001404d89923f3a001d1fd001e414c84982b70006421429f890b015a013403781ad215201f2026d053000602b48428177056e47f419482e5009902b6192918909310136007825707a2424c3248493035a1062001c04d00060222037d1fd04ae0f44037404d82b6414c15b909323fa003c8bf826b0c2206ac03e4003a126095c1e891fd000606b4026806f871a02ea026c00f20a6007c31d90550499000e0ad9053056e424c12b91fd0036003c0019105216a02a406e841880070a9c8fe90532126000c0d6815b056e095c00d800f01ae1fc420c806f009a142c0568a13141a280c5078a0501862852056c0fb015a1a6c2f681991e61035e12b83d123fa006c8c48308815b3b940d88ee2809b32ec06b869b198a06640e3400382b6414c15b909304ae47f400d800f015a0a9c0c680031976035c34d8cc501f606640e3810d1e41000e61080fb009a000c0958ee507ee07c44d1401b8726095c1e88453003503e64cd85b71369013622681851989006e026843501f244148bf813b0036415207cc0f9009a19040c6819a83730d0c0d6419b84ae414c044817907f6003c1e882b7137a122a026c25720a602240bc83fb01f2003c849819b04d6183402682b7034e12aa0cdc19b04ae414c044817907f6003c1e89093056e462482a89bd19e21d920cdc2c701de095c044817907f60f4484989bd0a62066a07cc1b9086a10c41c980f920ba421207cc257212603bc044817907f60f444de8f0f01ae03e416c41b984ae02241c9817907f60f4417389bd08a6378a0cdc3d108a63a6c7098e2d242a03ec06b40f987a20e941fc8696806f0fdc1fd8a5c801f066c12b8089001e0fec01384fd1256123c4948925006e24cc83e8399125d00de2218932801f00dc0dc819b03f2003c301826b04ae0f44849808909fa06ac48c892b01f63cac0e580f906823d3a0fcc7390a92262201bc25720a6066c044803701f624941d281b919ca1ce484982b31e9215bc007848f09fa24a4495847507960b5c17986d90f9a06b44978f2b0982092c34441cb894a128c7a685ff1ea906e6007867a83370224007825b01de095c849819b123203ec774419b8112095c1fb8920801f095c044800f07f6056c013400f801e) (ReplayFast.packedGroup 6 0x55601f803d1a39003e349800e82631e9435541298aaa156425840558aaa156402a400f8a6a14f40948131056e0ad40aa825d001d04a62aa855702e204a411d82b7161e367a0b8c93f046d05a62aa8d2d1a2e057e010826c82a712ec4c041398aaa155c587400f8b32155c2aa85590b2e03bc00741318fb608ea05fc5570ab204440518852811f15544c0408d811a023c05f80091aca3764286880f1be104ae37b8ca2801f1d9c00740858802021208ec0e30e05021621d808481e30cbc32e40df83323bf2065c0cb03e208a206cc179081e008479a80f1012503162178c82812f199c8138b928117063c17b4079823a0d5200cc097020e17c40b440138d7e0e64229838f0032004c0018d310d7e057c18e81ad0732144c4de8d19052d019e09580148033004c11980190083000c3c0401989ce149c1bc83232212144a009c0190a8e00a448584e701be004c292820701160d7a009c01908f61504842801302da0e6435f831d17e206a44de8d19109900660b6925f0032099c19190528033497c2ba83232109004e5f8816d09de155c0098019017a03140a98a27203201c435f80410016188c13481a7002a3fcc033847b02720eb2033c6651546128c7fa40418aae16a4098847b035100a60b68d6880330e642298399003211ec1898458803301e41cc816d00262fc400c845921420e0435b8131008100662b984470352099c152826280272fc40b68399002600a40b8819f048d004e513816d0d7e09c4390801300ce036400582a30c46006443b4171817a02fc22d40a98dd2078400e80a901ad05b60f38c5709de155c5f8925b06f21c841ca875d03de1e320b2d12f006d04ae14b81990e250416503819914e1005e23d801724ce20ec08292530b36036c01b86cd0bca0c3c0bd8417023305e48aa8460802f3f4400b40938512286200bc0370d9616e4010801709ce13bc0ab807320be1e5a00bc021006e04ac08c81790d8a196c049816300e6442416b815702ca44ec27982d311a2005c18c81e107c5059601b86c50cb629648718a6a82c71b2c2dc82528257058c3cb8163073201cc01b86c3206a0594095816d09210596877815b0ed1058e01b86c50cb613bc049839900e61b0c81a816314d6296401b86c509de196c40982d70f8a438a0b1c12b0596296a095c78502ad024e53c88e714d23f2c839403782560084166855f234e2a940b28037074e0f7a01bc165008e024c0b280470042161c8d38405006e217405188b8806f058c010858707e200da0b1c0210b0e0b342af91a702c5059601091a70b0e0594201887882cb00848d38a68825700840954163981e101445e4081810218920a2c081157104d60408508825b02042f54117810244f207bc081218903ae5b387e516a5037e273817e81bb03740f681f11aa1037668781e91a2503460c98b2c8187145417440b7907a00843b34099864e000a043cae901a22592042c1d31051020e52a88eb013226ca040c085025a037c3ee80830d8a17cc04081350fcd020e06f80c3022e0aac05b800a810304b406f87dd010e02042f9834d0ce2020c63b80dc8107037c0418087073a10a440040dd810a04b406f87dd0186045c155800b0002028c408874501e203743f38587008e1b14338842681bf04b404280c300021d0c06f86a303061b1c2fa851f0b0e20e41f880db05ae03dc34680ea81ef030c00080850e861a8c2fa883905ae045c155800b0d8e161c06d81fb0d4e177c04180870ea203da096c0850186045c155800b0002055c3a186a30d8e17d40fd858710720fc406d82d704de1fa4201870081d7030c3b183ff02f1037606181170556002c06d83ff008e1f9a05bc1fb106502160ab80c3022e0aac0058083010a1a8c35386c70bbe07ec166881d0a56157c3bf8fd10fc240fc40440858186045c155800b01d6045c15580dd025a1dfc0438085028a02dc27984e0828b045c14087ae816f030c08b82ab016e002a096c087010a1dd208bc0c3022e04b4061855d0f2104b62c18001018504ae06d8586822f1d640958117025904d60438081122104b609686c4825f1a2c16a412d8d421e0a08bc6c5022e030c2bf821f07321b140c486710106021c3c888030edd045e3138117025e1d340968790825f079c3dc41178ce2020c04381170f721efc1cc8a2110061ea2096c083010a09fa095c6c502ae1a8404280870ca61e4208bc2830e7903ae075879081ef1fa43a0880881d7030c04380850f5607ea06fc75f12de1d0a061c0c30eb20a043a940dd8faa0a043dc40c7883a000a061c78b0ede030c001841b0ec5030e1a5800307e2020c04380850e82196433a82d70bb6055c3a187910ef21394409877e8147187c05181fb0d8a0a0c345891b030a0b52051c1e30f2d01f60aa80c680df476c303405989e20162006c94d00de003402380a3018601ac375406f80de1d5400680470146030c035807d05e21c9c285826d0f0d030e051800d008e072403e82f1081a0e9c06191fb1ba1030e28580a3001a01f4178806f0cde011c2ac83c5018609b44c0900f0e4e1a1407640d7a3b2082a061c66f0186003402380a30526322c1cd40c380fa0bcc6318451018603ac01485ba8187056c051c00d1482011c005400d881a011c0068ca480fb1034864807d226a011c136861880fb36fc3a8866f00fa08c4832839a80fb))) (q (q (ReplayFast.packedGroup 6 0x15c03f8009009200f404180550b1e0ddc05540558ab248c2024c3170ab2347c32680828073010c02b807f000a004418b805500ba012468f8c730072020a024c597001e082c2aa803d0092170c8a78083191207c403a81270119020e2ab855501361b4202ec0050022003c2ab85551aee344c0e0803d01361b22021c05700fe001400883170012003c2ab85550ab20d141c9838706ba1bc402a813d008635dc68981c1007a191436483d1023e1304098404380aa070c0218d1f18e60d9c01c81450da21914109849f07a634bc3358d28808700f402485c3229e010c64486d1093e12842868c9880af01fc002800f00ae0d141a8835d1a4635ec02e8c8c80af01fc0028011062e00bc004800f0aae156404192a506b2015c6e08d231af60bf401e80490576170487686e11bba0de4055408380fe0014008800f0aaa165c105808f0a3e02440418c7c8123001428f8597001e082c2ab855501221bdc63940918022070c002851f0aaa1b5a047c055001e049c0478d231af632340df869d238e01d2047c5990122035a03fc0050b3201fc62a835906a2035c04780918df62aea03fc07f002200bc18b80bd0012024495280ab8bba0e6a048c07f062e31440028c3d001e311400885570aaa30bc047812700ea174489b809b24e9023e61e800f188a30bc0f8859704161554046c51f136501fe18b8c51058200bc05e8005187a003c6228011068a0d7461780430ba244dc370927518ca127c286405b987a1224627402f845a00ba029c00f01ba31f463981e518f100be18e80110aae14e429a8555096a260200fc08f002300140078011063a0c8c0118dbb18c2361c6968dcb00921704876801f07a20c14336849f06da0dbc0bb8dea803f004463080050646008c0078d871a5a01242e090ed0aaa156400f8467083d007e18e8dcb064636ec15e8deb06da0c041ec8ce8802314d429d801106ea0ddc1c683e502523792008cde518c20014008801f005d00560078d05002a345c0ce8d6a809306f439b402f801e361c69683291b9606f4066803d00ee1704876927508ae376200fc01118c20124002800f062e361c6968023037a033403b85c10b8643e48a7819d1a921b9c6b280910966007c6f884db1bb1007e0078d87106a0f6c1a28043192d00466308049000a003c2cc8597093e004418b92a11b0e34b401181bd019a01dc2e1858b005e33bc05d8dd9003e0aec02981f3076a0b741a28347192e02ac0a68b2b0409014e2ac904e805f0014008831700463184696800f1b0e06f406680770b92446c2e1914f2542127c03085990a7214f42cb83d1011a0c2c08981f300fe014c02d802f1bb2352415f820f03fe059c09a8249019e0ee401a82ab030219f4114407f9a5a003c6c385570aaa165c1058c9700fe1bdc31983450085016e0078d87019a06f40178d49041e07fc12483b9055608a406581e3250a325a017c53b035200bc675401198c2001400785990b2e361c69683291b9606f4066803d00220f44089864503e6376402d80d680230ca424f81290726068c0d48511002102f66288c590a6a155429d837306ee0e1c62a8c5d07ca036c1e98bc68093318405e8049093e003c062831d0646372c6dd8d87057a06f4066869d0b8243b4181927506da37641be8dea818b001469640bd800a34b463080c51b9600f4024849f001e361c6d881bd019a084403b80bd0b8237ac876837d24ea376205ec14901790316024800518c237949508311025234b401e800f1b0e03340de80770b86453c1c980c508d637ac1ea8ce8818b16642cb811303e618d4696800f1b0e155c2ac85970416325c0f880430df2276205ec36d028902de00780cd00aa35dc31a83d3022632aa024c0490a1600140078c611b0e34b46d88deb1be203340de803d042205241b8814480bb06f42a2804280ab003c06680c918f90126002800f0aaa15641bb81f5017a080c22c8393018a147c0b5402382aa313c0248c3c800b01740024011897a0e2a002c0050272155c29c85350022015401180b709761b5464e40b7811e0012011c139000a004402a83290aae14e429a802301a230ca02ac0090aae15542ac8981016e439c1bc807d04e1008e011810100aa32d2080c5570a7214d4068c6d50976023a011c555004609b2047c557011d008e2aa802110ee041c011800f0aae15542ac8cb719561ab423885c1083e43b41e883050137127c4c040238042155c29c85350aaa1b5425d8aa30a1612f2008c011000a003c2ab8559063a31646bf8db7019a00fc35685c3229e040465e80d101de078c093809b00463242080cce300ab041c0444011800a04e41f88329002201540b88c33021230da02ac5570ab20a7c008810d02163272008c5570aaa15640a088770622001c2124005800a0c746308de519d2042c04440058b32165c63083291b76372c01f82bd002207cc0028ce88023003c6c380cd0aae156436a80d101de352459681e3024e040c06785c30a5a453c6b2809b03ee325a002c00f1b0e03346e581071276170488880111bd6119c002824902020f4402a40059b9605d40028dad1a910016083800f1b0e033449d85c1002237ac0db800502ef19ac6f841758a7214d485984ba82e3155c2ac829e81af155c2ac82c506a20bf202ec05d001e155c2ac8597031a18ec35782fd06ba035a09cc1391b3d) (ReplayFast.packedGroup 6 0x7c1768fd109da0cc412a887d045e15f4136816f231205cc0538553077e073401985371546167c7a18ffd07ae021a019c5830d9a179404485b302f1008e337801f0436114c017826d006613c40c68f8b00461bda019c2ed006610c4099908c805f0bb401c8431005e0d8c10b80e901ce00d400f804d004900be27884ed005d00e600f80a5007213b40124039803e19bc229868f007214dc30f80fd00f500e68828332805f007c012c6df0047187c3fe401f8046193c01183930cde1624012802f058e45fc003818d08a6007c43b86f70a6e393c7c7810b1e45007e01081790dca007a017c58900460e4c1f8800702f21b7c8f48796804b1d84002838702361d742768023086242a478e859c804700140118025064e106c13880a7012a35a2012c2ed058e009402c864a804b0094330402388620bb40178023078d00be19383f1005e13c42c48395072619bc01c80a50c1e00ec29b83a30042369c110806e8077114c1998738807310c417684f106c60e1c3ae86391e3a1ce2017c3930b1210c427882ed06c619bc22480310a9a427c1f886eb006e1b342f28118804f05e43a788208047152439c401f934a028c5374015800a1672008d0910c2900268f48007800e1afc0038009083a414c0048007083a000c8ff826680132a1c003800914d6009c0448a090b6e287a004d077146a34c4003ca1f000e0a0451a4007950a2a1c004806b000e059454183950012001c23a8a8500d60084543855d24c203b2003c01500222a14004806b006e1b14350868b00422a1c2ae800714fe2a0c1068a5b018201a4524825102ad0056542800900d600dc362868b07920b52004ca7d143e490c0048011950a2a1c007c00102c6469a004c16d1505001e80d8a1e800b00148bf8009000e001400785990aae15542cb831f0a4e439c4c08dcb19d205740f94009800e003c2cb8527001215546f285571302001c6f3800f1afe379428b80050a7214d425b81951a4e06fc4974009864e0012003c005231200141938011002a044c1e88007001215542ac883d096215540ad8270802b001c002800f0aae15542cb8d270dee44141054011800a45fc2cb800f002a082c00385570aaa04aa003c0052312001c002800f0aae165c156812502d1001e0028007003e0c9c6f24007802200242798007234e1b2c2dc802307e200440029189001e14d42aa85590b2e14ec25880bf19920f9410583830d21008e1f880050aae14d42aa85590a760e6418f83e500be08e4212400787e200142ab85350ab214ec00390d9084900462798437002200047704011801e165c0029189029e1cbc10285590022008c88280528047217420189e080230044002802322fe32f2011c14f070a11a422c4011800a46240a7872f086e004419380228023002427985570ab216fc77080110226001c1fe888c8047003c2cb8205004635fc6938d5f03ca26d2011c559119e044a00fc0090aaa057a00ad105000900260028009064e366400285350aaa156429d84b1063e0faa004c399000a155c29c85350aaa0c7c6cf8153000a367c00483251b220c9c6cc800f1ad6065468b85bb037e122466485570aaa15642f04005800a0e6400a8377029e116200ac0050aaa156400f80050a7614d401783e5002a00e40178005072a008c030800f0aae15646f08d7f1b563714066821102920db409685c10652379405781c300ee020401d83d92462327201cc53b0a6a00bc1f28559000a0e642aa8045129e0012017c023000a003c18b802f007233649508db91ae636dc0a3800907aa03340e1893f01fe054406a8cfc80730a3429a853b07d2003c2cb852709e60e541cc85570aaa15644a78de51bd633a4098807907aa0b6c5ca903b0e8d00be29a853b07d200141cc8023001e15542ac80391ade36ac0178db0807314d429d83e9000a003c18b8399004615542ac8039254235cc0178db6807300140118039029214d429d83e9072a0e64030800f0aae15542ac803f007a37946748d8707aa042c0988079019a084416d9209172e29742e08441025900f60028023007214d429d83e9072a0e6400785570aaa156401e8ccf1afe0f54098807905b62e54010861e807b008c01f80050072052429a853b07d20e541cc85150aae156406681c304221ab411581450b92078c1b485a70186022c6778d23091201ea01cc5350a760fa42ac8399001e15546c18de11bd600be0e186788047001429a853b004631641f48014804700142aa8559003f1c8c18e8d7c802b15542ac8399096100461fa8112800b003c0028011005e00e41948015188a316461e805b037e007a00ac02f002200e41948005001e00546bf8d131ae60704244801f8aae15542ac8981130a256418885b4802b00bc00880390652001401185570aaa156406681c300ee170487c803d003e260424f83110cf20e4c00a89850d6a254c16d8d1d033a34f200ac555004203b41348014803f00f400280390046033400881c300ee17242d3802f0652155c2ac801f093e09ec188892f0a2e34bc6de8489084a135a01ec005005e349c00880391b6e12240e185570aaa027201cc02f0072115c6e9802f007231640078d7f000a349c01e83171b8a0044368849f003d00e600883170012003c03f8057008600e402e81f5016e360a01cc0050072004418b802f254a155c2ac8043015e)) (q (ReplayFast.packedGroup 6 0x41ca91690d961b0c2ec86210072010c00d8047138a153c4fe404393f227ec4e18849139900e6000803905062d048da8b42807345a436585d922ce006c3b98283007100fe010801100160014000800f00a2060c6d6802902da076c01f91690d8640d4021804500920a0c51684fb2522001a024c00105062afc5a18199039d0116000804513f6270c2de89cc808b45a436585d9008e011437189d6808f274412089b6808b11e48b486c30c421b143508007065e31b485c82750fa2271a021c04313ba27cc4ea802b13ed010e14184df09022c940158b1a807f288401f828313d900fe14189f0807309045a24029800215fc8b486cb0b7200a201ac3a1000d00ce01c9140805f495c2e68a148037006c92b870a80430014010857f006e1b2c000802f002e087c2dc85d70a3100be01b86cb0b7200042bf8029843e055c28c905f23b90086005800502da00440bc81570f2e008414189a3072a001c7e689a0804305e415580010042001c50d83ff006e1b0c81a86c50ce2196c12490871ec64a448eb8c4c804305e40b6828b0042268a005c02f0016004400280290c9e00c473980930312055c019802b1e6900ce8a180b4805300bc00280290c9d00be039800b006e1b2c2dc800102ae417c739401180220a74008815b1ce5006e27a85228023006c0088001234e1b2c2dc83990c5900b627788471026036c8cc401b80220e640398daf000a004427780b300a2061c23e822103c21ba2008c005002201448c48005003615fc0ad8271085e029c485401b8002469c36585b9001e0bbc8d5801105de00141cc80510306003c00d815b0aba002c4e9802f038a04dc0cb89f30c26005a00dc2a905dd004600782ef002245b40ab401185de0014018800f02b626bc14c899e801319a404b4005801200146e8400982ae002400d8011005a056c00091a70d8640d4002857f043e05e41f78035006500b600d815b000a1ff400280010022469c36685e5005a301c003843b007e2e9c00682b0807f0ffc230402d800e000400891a70d8640d42ae801b000a00242bf802d181211f44f48221034100b600280010022469c361903500124a4427b8b37000a302457d82951ec6001a00dc005153a003c004801b00e60a640ab401b8012002c01b86cb0b7200140008b6320be2d92004c005081e056c0044011800a2a72004c03f001200b400280570312001c08891e91539002600580570036002c0038057003a009c00280110d8a010c00481788087002c0028b89183e2ce45d5851b04f100fe00287fc805b00142074021800e0ffc8f4400f805a0084388876b016a003a016c00512510086499802108be0bec004402b9f9a001a010c1790732003e497800f1265001630f80370d8a1a2c16a802b0aa2060c2a48543007e001430f8021000e01242bf804d02ae0cbc13890048057187c01b86c50d160084015803f0086147c01680f319cd00b6015803f0086147c02980e70f2a00b40238045006e1b342f286c3206a1b2c2dc802118ee05e402a82811466055c0158e7320be206c256820d2161015650e88a51ce5014e015803f0086147c01b86c50d16008407992648093012403580370d8a1a2c02984cd007e03b40c1816080a7014c015803f005a01540068073041a015c0008b5116922d2c8d386c3206a2d3400384430b41015e00e875480ab01b4010803f0a3e060c01b86c50d161d7c58e800700da00dc3628671005600b4023803f14ae291c35888d880a70aac024402b8056187a024c03f012500ae01f80490056024c01b86c50d160084029402b809200dc362868b004200ac029c2db0c5214a4072402b807e03b401f8021006e1b14345802b03061d7c58e404d807e03b2015c049005600dc36190350d8a1a8401f8045009a1574029805505022d3c4f4827504f901561408b4c80a70b6c072404d808a2214022803f004200dc362868b090e20e414080ea809300ac01b86cb0b720084532825314d100ae021802d007e147c022857f009200ac13880a70097012c82a4049807e011424380d8808b00fc0768043830600dc09786c4807f187c01b86cb004200b42788157007e0ae430f80370d8a1a2c16a81830d42055c0168477004220e416b80b909e201cc10c829c807f187c01b86c50d160b540c186a102ae00b423b802110720b5c05c8d68805b055c327806b006e1b143458021090e1d7c09280a3000e193c0358021006e1b14345875f007e1b0c81a8671090e26741428d85008605e49488f63120e42fc13b802d189a4aa2021c03f0c9e01ac01080370d8a1a2c168403f807e01cc327806b006e1b1434582d50296443201fc64f00d600dc36585b9047201ca00ec03f0b2600741059105007e164c00e820523a2082c050860703c60c8405382ff00ca083c61f82ab056635e403881df067e46b48ac90cf06ca03da00ec593007e010c924801d211d010e8828158807f462405382b300e20adc8728595003e02945f08732807b038c65483f7218100ee20a8002807310ec00340358ffa011c8fc800101a62a72019cbd90002036c0698bda802b13c42168014805f08944fc4005800a1c1a015c0050bf5009e0028094804b001490e402390b6235200fc7310cde001c00f8393004e1bac00fc39301fa10c41768023079a0eac00f813b014a0092011c023000a19bc229802f0056) (q (ReplayFast.packedGroup 6 0x1fcc499401f807a00dc00f8049027e2982024c03d006e281200fc03d003a007c0258a70803f004c024804d02f200f400e80890f261a0432d8c7101c2007c3d3404d802605e401e801d009a24cc50a813f1549013621f8a711246012e09f8a0680930c9c01e4013807e00f2001c003012500060098000808f000c6b44045800639ca021c413000101068fe8000807f1074000403da0a6000201dd085000100e62ba8000806f106c0004035800628ca019c003146100c60018a2e805f000c51d402d800628fa015c003123900a60018a38804f000c521402380062802010c0031e69007e001861a803b1054000401b8d7e000200cd1ff0001005607a800080230004001841b05bd003e0018266800b15942b38a70800700040078003000a327c00a8a4f0aea280c09f891e800b0004001800f0112031c0bc8005148a004452b843f073e099416c8a02802b111c00040038002055c00880c702f2000c1f89029000d004600080c702f20014007801500060fc452c8a470022004c53c8a6f05b6055c07880068023000400a8a751a62281c0ab801114e211e427a821d1245004600a801105ae001452c800f148e0b6c53780191025004600080c702f2005453a800514b2000c1f88923063a004453784cf12261a042324011800200540088d310f6e0066277801a8023000400a8a71124613240018d31020a06b41918fb8801f004400c800f0a1e00040088019003e0074063899d02f2022469880f8803f004432080190ffa000400e80890022190400c8283031a246c6988185099e27fc07d8f24803b004400c80150037287414189a4801f000400784e8803300740134011800200540028011011203bc00f8021002634c455586a908e636b40ab801914b2237453a8a711246281c07184c901bd00660448005003229844908a65140a132407d81991e5d006600080c702f2006c47488e509ea006200dc0010112031c0bc800307e2006c654803d0cbe283c50985d90ad6132427a8023095100860008089018e05e400a800514de297c471811d1539007e0008089002200540028fd11a6229bc52f88e3007a2832008c3950021006635e88ec8023000400a8005018e05e4044801114ea2994474811d155d0046044800501de0064008801f099e1df4010402381c632a43318af10bd20f6408740218002327c0638179002a2374472833d11d9007e462801b8002031c0bc8089002a248c08e893280230004044801504ca004449188c5007a2462008c00104ca000c0638179011200541f884cf00222374469839f003610dc67a401b8002022400a88dd04ca234c07d80c702f202b47ab40118002000c0718327002100660028a6900020224002801514b2031c0bc80178246055a00ac03b00010046000800501de09942678e170022022415b90b30031004615b8584801f00040028003000e107401d8453001e03bc008833324ee088c011811503a1004604c8000801f012c000853f088e076414d80010076000c20e84530666051c03182b3056e0774038832104220cac8ac83e106da0f6408b913706020c1c15d84a11e3a0dfc19b4005800a0002006cc9f0001002e020800080130d0c000c0010051001620d800280030004008821e8003002c00b80070a2a0024000800d001e055c0028b0f013d002e003800b004200ac00e801502f2007c00780850059003600b800b0a2a00240008157000a11dc006801b0846001a012c315000d0026019800709de002c10f800902f20084015801d00490046017802a8013055c0a18017001200c401a40098002050c00b851500220a140048b0f024100d60048157006a003c12c802c806b050c00f8016806700ac014802f89d6315c1c78231072a01f4054400180022a6a016c00110ed00ae0008a408053000436f402180021baa00dc00114ed005e0008a5480230004515400f8002299a005c0011561002600088ea800b0004558814b043d00060088009000a002c0008017009e00dc36190350312001c3cb85d72521002e0028009001e002c01480b502da1cfa007c29d000e000401b86cd0bca00240088005051e013c06d89170311000600580050002003c0b68028801f0014004801f00a200046d6800f0afe09b4033400180020014004801f00a220ec2bf800f04da42cc8c481d717ee0bd2004c01100122974002801b005613bc000802101b6161c362865b006a3f2c1db40218036001401088470055002600280110042006c015802d000200bc8d386c3206a00cc00080050022002c010801b005600bc8d386c50ce2196c01684ef02da211c7e8881301b60b5c00383a303aa0022017c02d09de00044238fd11026036c16b85870d8a17cc32d81af238a001a016c02d108e036a016c0011612160c36685e50d8a196c423802d14ba2edc5c58460805b00b4003402b82ae1e5c15487970056143c00280111442000400d847b09ce1c7c8bc838f03b642bc8d386c3206a001c21d929109e645ec343402b800a006c23d802100220004141850f0e3e00bc4df89bb005626e2017d109234e1b0c310855d052a1dec11e84f3049e065c2d2401b80420004007803f003600bc1ca91690d86137c240903500721eb44fa4039a2da13dc4e5825f138100be00d803f000a00c4208401b807e00840058005001e006c0b680311bd200bc6d7401ba2ce) (ReplayFast.packedGroup 4 0x200144948933000624ac416801f00220014499801b1246248435e81788007001400389330036248c0208009000605e2002c00b000a00041714005800e007c0bc801b001a003c01d83f1002600140018a71105a00ba009c011001e00ec1f8801b001a29a453c8aa508ea131439a90f2801b0114004801b0082002c0bc8281143a000e00883f12366196c1ca80211d12000a005c00b00030004003400b8052009c005801100660fc401f801d000e05e401a91b30cb63a241ca8030800f022400d80110042001c00f817900260054006802c802b001c0098045003e05e40038291002e28a2009ca79006a0a4450e400d8056009a003c00d0022004c0038179155e29942008ab7003629d2009c011000e05e40098a69004e24cc20082270029004e0038013003605e40f58035002a089c4914013802600e40114007800e00643894007808600940038019140d009600c8a14800f004400380191409001e0ab8567000e168c0208f76800f0fdc00380191426009450140078db6011c338865b0162001a017c62f000d00ae0a586bc80470fc401d401f8032004a00ac2af08c9003e01c8012801b0034124800e8027003c006c015001a004c011802b027e00ba009c013009a05e400f8919007a0fc4231867f206a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31148 : (runProg 6 (evenMask 217) (s31148,get4 s31148 0) p31148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4635 u109 109) u117 117),(R Z7753 u28 28),(R u1 Z3 1)⟩,⟨Z1121,(R (R Z5314 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2255,(R (R Z5836 u109 109) u127 127),Z2255,Z2255⟩,⟨Z3501,Z6724,Z3501,Z3501⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2547 121),(R Z6062 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3759,(R Z6841 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z517,Z5022,Z517,Z517⟩,⟨(R Z1787 u36 36),Z5500,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2848,Z6268,Z2848,Z2848⟩,⟨(R (R Z4047 u76 76) u127 127),Z7124,(R (R Z4047 u76 76) u127 127),(R (R Z4047 u76 76) u127 127)⟩⟩,⟨⟨Z859,(R Z5178 u84 84),Z859,Z859⟩,⟨(R u71 Z2021 71),Z5718,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6520,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R (R Z4298 u26 26) u90 90) u117 117),Z7516,(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4694 u117 117),(R Z7849 u116 116),(R u65 Z24 65)⟩,⟨Z1182,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1182,Z1182⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3572,(R Z6753 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z290,(R (R Z4875 u76 76) u127 127),Z290,Z290⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5409 u26 26) u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2619,Z6108,Z2619,Z2619⟩,⟨Z3803,(R Z6883 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1853 100),(R (R Z5543 u93 93) u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u104 Z2907 104),Z6376,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4150 u84 84),(R Z7211 u75 75),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z942,(R (R Z5197 u26 26) u90 90),Z942,Z942⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6564 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4356 u117 117),(R Z7586 u116 116),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1251 57),(R (R Z5350 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2409,Z5980,Z2409,Z2409⟩,⟨Z3645,Z6793,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z327 71),(R Z4901 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1672 1),(R Z5428 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,(R Z6162 u116 116),Z2667,Z2667⟩,⟨Z3854,(R Z6913 u75 75),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5110 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5581 u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6424,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4197 u93 93),(R (R Z7253 u28 28) u75 75),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨Z986,Z5217,Z986,Z986⟩,⟨Z2171,(R Z5791 u109 109),Z2171,Z2171⟩,⟨Z3351,Z6630,Z3351,Z3351⟩,⟨(R (R Z4420 u93 93) u127 127),(R Z7616 u116 116),(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1392 u75 75),(R (R Z5377 u26 26) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6022 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3713,Z6814,Z3713,Z3713⟩⟩,⟨⟨Z440,(R (R Z4945 u26 26) u90 90),Z440,Z440⟩,⟨(R Z1736 u36 36),(R Z5472 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6212 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3885,(R Z7039 u75 75),Z3885,Z3885⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R Z5158 u84 84),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R u104 Z1966 104),Z5638,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3021 57),Z6480,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4274 u26 26) u90 90),(R (R Z7360 u28 28) u116 116),(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5276 u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2220,(R Z5812 u117 117),Z2220,Z2220⟩,⟨Z3390,Z6690,Z3390,Z3390⟩,⟨(R Z4551 u127 127),(R Z7693 u28 28),(R Z4551 u127 127),(R Z4551 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4647 u109 109) u127 127),(R (R Z7764 u28 28) u116 116),(R u1 Z10 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2266 u36 36),Z5840,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3509,Z6734,Z3509,Z3509⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4859 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5397 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2576,Z6074,Z2576,Z2576⟩,⟨Z3775,Z6849,Z3775,Z3775⟩⟩,⟨⟨Z550,(R (R Z5059 u84 84) u93 93),Z550,Z550⟩,⟨Z1791,(R (R Z5505 u117 117) u127 127),Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6288 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4086,(R Z7134 u28 28),Z4086,Z4086⟩⟩,⟨⟨Z909,(R (R Z5183 u84 84) u117 117),Z909,Z909⟩,⟨(R u104 Z2058 104),(R Z5742 u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3107,(R Z6528 u116 116),Z3107,Z3107⟩,⟨(R (R Z4306 u26 26) u90 90),(R Z7527 u28 28),(R (R Z4306 u26 26) u90 90),(R (R Z4306 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4706 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,(R (R (R Z5337 u26 26) u90 90) u93 93),Z1203,Z1203⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,(R Z6757 u75 75),Z3608,Z3608⟩⟩,⟨⟨(R Z295 u72 72),(R Z4884 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2634,Z6124,Z2634,Z2634⟩,⟨Z3821,Z6888,Z3821,Z3821⟩⟩,⟨⟨Z657,(R (R (R Z5082 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5555 u93 93) u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2939 57),Z6390,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4162 u84 84),(R (R Z7217 u28 28) u75 75),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5201 u26 26) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩,⟨(R (R Z4391 u93 93) u109 109),(R Z7590 u28 28),(R (R Z4391 u93 93) u109 109),(R (R Z4391 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1341,Z1341⟩,⟨Z2418,(R Z5990 u28 28),Z2418,Z2418⟩,⟨Z3663,Z6799,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4921 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),Z5433,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2673,(R Z6180 u75 75),Z2673,Z2673⟩,⟨Z3861,(R Z6949 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z725 7),(R Z5118 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5599,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6442 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4248,(R Z7261 u75 75),Z4248,Z4248⟩⟩,⟨⟨Z1023,(R (R Z5227 u93 93) u109 109),Z1023,Z1023⟩,⟨Z2185,(R (R Z5795 u109 109) u127 127),Z2185,Z2185⟩,⟨Z3357,Z6644,Z3357,Z3357⟩,⟨(R Z4438 u109 109),Z7629,(R Z4438 u109 109),(R Z4438 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5381 u26 26) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2487 80),Z6030,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3725,Z6820,Z3725,Z3725⟩⟩,⟨⟨Z484,(R (R Z4949 u26 26) u90 90),Z484,Z484⟩,⟨Z1744,Z5479,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R (R Z6226 u75 75) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7049 u75 75),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5165 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z5643 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6492,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4278 u26 26) u90 90),(R Z7491 u28 28),(R (R Z4278 u26 26) u90 90),(R (R Z4278 u26 26) u90 90)⟩⟩,⟨⟨Z1079,(R Z5287 u109 109),Z1079,Z1079⟩,⟨(R Z2238 u75 75),(R Z5816 u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3425,Z6700,Z3425,Z3425⟩,⟨(R Z4587 u127 127),(R Z7733 u28 28),(R Z4587 u127 127),(R Z4587 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4659 u117 117),Z7822,(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2273 100),(R (R Z5849 u117 117) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3521,Z6742,Z3521,Z3521⟩⟩,⟨⟨Z247,(R Z4865 u76 76),Z247,Z247⟩,⟨Z1557,(R (R Z5401 u26 26) u90 90),Z1557,Z1557⟩,⟨(R (R Z2586 u54 54) u58 58),Z6086,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3782,Z6863,Z3782,Z3782⟩⟩,⟨⟨Z599,(R Z5068 u84 84),Z599,Z599⟩,⟨(R u100 Z1799 100),(R (R Z5513 u93 93) u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6356,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7168 u116 116),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5187 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2064 104),Z5756,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6538 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R (R (R Z4311 u26 26) u90 90) u127 127),(R Z7562 u116 116),(R (R (R Z4311 u26 26) u90 90) u127 127),(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4716 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1223,(R (R Z5342 u26 26) u90 90),Z1223,Z1223⟩,⟨(R u126 Z2391 126),Z5956,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R (R Z6762 u75 75) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4888 u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1637,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1637,Z1637⟩,⟨Z2657,(R Z6132 u28 28),Z2657,Z2657⟩,⟨Z3826,Z6892,Z3826,Z3826⟩⟩,⟨⟨Z683,(R (R (R Z5086 u26 26) u84 84) u90 90),Z683,Z683⟩,⟨Z1885,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4172 u84 84),(R Z7226 u75 75),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩,⟨⟨Z971,(R (R Z5205 u26 26) u90 90),Z971,Z971⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨Z3325,(R Z6594 u116 116),Z3325,Z3325⟩,⟨(R Z4400 u93 93),(R (R Z7595 u28 28) u116 116),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2434,Z6002,Z2434,Z2434⟩,⟨Z3670,(R Z6804 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z389 1),Z4931,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),Z5437,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z6192 u75 75),Z2681,Z2681⟩,⟨Z3866,(R Z6969 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z745 71),(R Z5145 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1951 104),(R Z5607 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z6450,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4258 u26 26) u90 90) u93 93),(R Z7287 u75 75),(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩,⟨⟨Z1041,(R (R Z5234 u93 93) u127 127),Z1041,Z1041⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨Z3375,Z6652,Z3375,Z3375⟩,⟨Z4452,Z7637,Z4452,Z4452⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4794 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5385 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6040,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3735,Z6826,Z3735,Z3735⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4956,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1752 100),(R (R Z5487 u109 109) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2818 126),Z6244,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3998 u76 76),Z7091,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5169 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6500,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7499 u116 116),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨Z1088,(R Z5297 u127 127),Z1088,Z1088⟩,⟨Z2242,(R Z5821 u109 109),Z2242,Z2242⟩,⟨Z3437,(R Z6710 u116 116),Z3437,Z3437⟩,⟨Z4604,(R Z7738 u28 28),Z4604,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4684,(R Z7830 u116 116),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5329 u26 26) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z5854,Z2280,Z2280⟩,⟨Z3545,(R Z6748 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z267,(R Z4870 u76 76),Z267,Z267⟩,⟨Z1577,(R (R Z5405 u26 26) u90 90),Z1577,Z1577⟩,⟨(R Z2610 u116 116),Z6098,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3789,Z6871,Z3789,Z3789⟩⟩,⟨⟨Z620,(R (R (R Z5073 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R u100 Z1846 100),(R (R Z5520 u93 93) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6364 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z7185 u75 75),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨Z926,(R (R Z5191 u84 84) u127 127),Z926,Z926⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5761 u109 109),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z3205 126),(R Z6554 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4334,(R Z7578 u28 28),Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4728 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5346 u26 26) u90 90),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2402,(R Z5964 u75 75),Z2402,Z2402⟩,⟨Z3633,Z6770,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4893 u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5424 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2662 u116 116),Z6144,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3830,Z6897,Z3830,Z3830⟩⟩,⟨⟨Z696,(R (R Z5101 u84 84) u127 127),Z696,Z696⟩,⟨Z1897,(R (R Z5576 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2951 121),(R Z6412 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4184 u84 84),(R (R Z7246 u75 75) u116 116),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z977,Z5211,Z977,Z977⟩,⟨(R (R Z2159 u46 46) u58 58),Z5786,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3335,Z6618,Z3335,Z3335⟩,⟨(R Z4411 u93 93),(R Z7610 u116 116),(R Z4411 u93 93),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4777 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1388 u75 75),(R (R Z5373 u26 26) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6014,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3707,(R Z6808 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4941 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1718,(R Z5442 u127 127),Z1718,Z1718⟩,⟨(R Z2691 u36 36),(R Z6202 u75 75),(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3881,(R Z6990 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R u80 Z794 80),(R Z5151 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1957,(R Z5621 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6464,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4263 u26 26) u90 90),Z7308,(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨Z1049,Z5268,Z1049,Z1049⟩,⟨Z2207,Z5805,Z2207,Z2207⟩,⟨Z3384,(R Z6666 u116 116),Z3384,Z3384⟩,⟨Z4464,(R Z7683 u116 116),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u30 Z1455 30),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u57 Z2518 57),Z6054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3753,Z6835,Z3753,Z3753⟩⟩,⟨⟨Z499,(R Z4965 u127 127),Z499,Z499⟩,⟨Z1756,(R Z5493 u127 127),Z1756,Z1756⟩,⟨Z2830,(R Z6256 u28 28),Z2830,Z2830⟩,⟨(R Z4032 u76 76),Z7103,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5173 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5710,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3059 121),Z6508,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4291 u26 26) u90 90),Z7508,(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨Z1112,(R Z5307 u117 117),Z1112,Z1112⟩,⟨Z2248,(R Z5829 u109 109),Z2248,Z2248⟩,⟨Z3446,Z6715,Z3446,Z3446⟩,⟨Z4616,(R (R Z7746 u28 28) u116 116),Z4616,Z4616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4636 u109 109) u117 117),(R Z7755 u28 28),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),(R (R Z5316 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2258,(R (R Z5837 u109 109) u127 127),Z2258,Z2258⟩,⟨Z3503,Z6725,Z3503,Z3503⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2548 121),(R Z6064 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3760,(R Z6844 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z518,(R (R Z5035 u109 109) u127 127),Z518,Z518⟩,⟨(R Z1788 u36 36),Z5501,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2850,Z6272,Z2850,Z2850⟩,⟨(R (R Z4048 u76 76) u127 127),(R Z7126 u116 116),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨Z864,(R Z5180 u84 84),Z864,Z864⟩,⟨(R u71 Z2022 71),Z5723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6522,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4299 u26 26) u90 90) u117 117),Z7518,(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4696 u117 117),(R Z7851 u116 116),(R u65 Z25 65)⟩,⟨Z1183,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1183,Z1183⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,(R (R Z6754 u28 28) u75 75),Z3575,Z3575⟩⟩,⟨⟨Z292,(R (R (R Z4879 u76 76) u109 109) u117 117),Z292,Z292⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5410 u26 26) u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2620,Z6114,Z2620,Z2620⟩,⟨Z3805,(R Z6884 u75 75),Z3805,Z3805⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5079 u26 26) u84 84) u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5544 u93 93),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2908,Z6378,Z2908,Z2908⟩,⟨(R Z4154 u84 84),(R Z7212 u75 75),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨Z943,(R (R Z5198 u26 26) u90 90),Z943,Z943⟩,⟨(R u57 Z2091 57),(R Z5773 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6568 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4360,Z7587,Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2413,Z5984,Z2413,Z2413⟩,⟨Z3647,Z6795,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4903 u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),(R Z5429 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z6164 u116 116),Z2668,Z2668⟩,⟨Z3858,Z6918,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4200 u93 93),(R (R Z7254 u28 28) u75 75),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z989,(R Z5218 u117 117),Z989,Z989⟩,⟨Z2177,(R (R Z5792 u109 109) u117 117),Z2177,Z2177⟩,⟨Z3352,Z6632,Z3352,Z3352⟩,⟨Z4426,Z7622,Z4426,Z4426⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1393 u75 75),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6024 u116 116),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3715,Z6815,Z3715,Z3715⟩⟩,⟨⟨Z453,(R (R Z4946 u26 26) u90 90),Z453,Z453⟩,⟨(R u100 Z1740 100),Z5474,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6218 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3886,(R Z7040 u75 75),Z3886,Z3886⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5159 u84 84),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1975,(R Z5639 u117 117),Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4275 u26 26) u90 90),Z7367,(R (R Z4275 u26 26) u90 90),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨Z1076,Z5278,Z1076,Z1076⟩,⟨Z2223,(R (R Z5813 u117 117) u127 127),Z2223,Z2223⟩,⟨Z3413,Z6692,Z3413,Z3413⟩,⟨Z4554,(R (R Z7695 u28 28) u116 116),Z4554,Z4554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4648 u109 109) u127 127),(R Z7765 u28 28),(R u1 Z13 1)⟩,⟨(R Z1128 u94 94),(R (R Z5320 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2269,Z5841,Z2269,Z2269⟩,⟨Z3512,Z6735,Z3512,Z3512⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5398 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6076,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3776,Z6850,Z3776,Z3776⟩⟩,⟨⟨Z555,(R Z5060 u84 84),Z555,Z555⟩,⟨(R u100 Z1793 100),(R Z5507 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6292,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4116,(R (R Z7135 u28 28) u116 116),Z4116,Z4116⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5184 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2059 104),(R Z5753 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6532,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R (R Z4307 u26 26) u90 90),(R Z7528 u28 28),(R (R Z4307 u26 26) u90 90),(R (R Z4307 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4707 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1205,Z1205⟩,⟨(R u126 Z2386 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,(R Z6758 u75 75),Z3609,Z3609⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4885 u76 76) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1606,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2635,Z6126,Z2635,Z2635⟩,⟨Z3823,Z6889,Z3823,Z3823⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,(R (R Z5558 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6392,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4164 u84 84),(R Z7223 u75 75),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5202 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5778 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6586,Z3321,Z3321⟩,⟨(R (R Z4392 u93 93) u109 109),(R Z7591 u28 28),(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4761 u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R (R Z5366 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2423,(R Z5992 u28 28),Z2423,Z2423⟩,⟨Z3665,Z6800,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4923 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),Z5434,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,(R Z6184 u75 75),Z2675,Z2675⟩,⟨Z3862,Z6955,Z3862,Z3862⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5119 u84 84) u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5603,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6444 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4254 u26 26) u90 90),(R Z7262 u75 75),(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨Z1027,(R Z5230 u93 93),Z1027,Z1027⟩,⟨Z2186,Z5796,Z2186,Z2186⟩,⟨Z3359,(R Z6646 u116 116),Z3359,Z3359⟩,⟨Z4446,(R Z7630 u116 116),Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5382 u26 26) u90 90) u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6032,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3729,Z6822,Z3729,Z3729⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4950 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1746,(R Z5480 u127 127),Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R (R Z6228 u75 75) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),Z7082,(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5166 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z5644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R Z6494 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4279 u26 26) u90 90),Z7492,(R (R Z4279 u26 26) u90 90),(R (R Z4279 u26 26) u90 90)⟩⟩,⟨⟨(R u30 Z1081 30),(R (R Z5291 u109 109) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2239 u75 75),(R Z5817 u109 109),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3427,(R Z6702 u116 116),Z3427,Z3427⟩,⟨(R Z4590 u109 109),(R Z7734 u28 28),(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4664,Z7827,(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R (R Z5324 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨Z3522,Z6744,Z3522,Z3522⟩⟩,⟨⟨Z261,(R Z4866 u76 76),Z261,Z261⟩,⟨Z1560,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1560,Z1560⟩,⟨Z2605,Z6090,Z2605,Z2605⟩,⟨Z3784,Z6865,Z3784,Z3784⟩⟩,⟨⟨Z606,(R (R Z5069 u84 84) u117 117),Z606,Z606⟩,⟨Z1808,(R Z5515 u93 93),Z1808,Z1808⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6358,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4130 u84 84),(R Z7170 u116 116),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5188 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5758,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 Z3197 126),(R Z6544 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R (R Z4312 u26 26) u90 90) u127 127),(R Z7566 u116 116),(R (R (R Z4312 u26 26) u90 90) u127 127),(R (R (R Z4312 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4719 u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5343 u26 26) u90 90),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u126 Z2393 126),Z5958,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3618,(R Z6763 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z305 7),(R Z4889 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u80 Z1638 80),(R Z5418 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2658,Z6136,Z2658,Z2658⟩,⟨Z3827,Z6893,Z3827,Z3827⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1888,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6404,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7234 u75 75),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z973,(R (R Z5206 u26 26) u90 90),Z973,Z973⟩,⟨Z2140,(R Z5782 u127 127),Z2140,Z2140⟩,⟨Z3326,(R Z6596 u116 116),Z3326,Z3326⟩,⟨(R Z4404 u93 93),(R Z7596 u28 28),(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4774 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,(R (R Z5370 u26 26) u90 90),Z1369,Z1369⟩,⟨(R (R Z2448 u109 109) u127 127),Z6004,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3671,Z6805,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4937 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),Z5438,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2684,(R (R Z6194 u28 28) u75 75),Z2684,Z2684⟩,⟨Z3868,Z6976,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z751 71),(R Z5146 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1952 104),(R Z5616 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2964 121),Z6452,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4259 u26 26) u90 90) u93 93),(R (R Z7288 u75 75) u116 116),(R (R (R Z4259 u26 26) u90 90) u93 93),(R (R (R Z4259 u26 26) u90 90) u93 93)⟩⟩,⟨⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z3376,Z6658,Z3376,Z3376⟩,⟨Z4458,Z7639,Z4458,Z4458⟩⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z162,Z162⟩,⟨(R u30 Z1448 30),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2507,Z6046,Z2507,Z2507⟩,⟨Z3737,(R Z6829 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z491 u90 90),Z4957,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1753 100),Z5488,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2825,Z6248,Z2825,Z2825⟩,⟨(R Z4010 u76 76),(R Z7093 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5170 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5651 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3047 121),Z6502,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4286 u26 26) u90 90),Z7500,(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨Z1103,(R Z5303 u117 117),Z1103,Z1103⟩,⟨Z2243,(R Z5823 u109 109),Z2243,Z2243⟩,⟨Z3439,(R Z6712 u116 116),Z3439,Z3439⟩,⟨(R Z4607 u117 117),(R (R Z7739 u28 28) u116 116),(R Z4607 u117 117),(R Z4607 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,Z7831,(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2282 100),Z5855,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3546,(R Z6750 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z268,(R (R Z4872 u76 76) u117 117),Z268,Z268⟩,⟨Z1578,(R (R Z5406 u26 26) u90 90),Z1578,Z1578⟩,⟨Z2611,Z6100,Z2611,Z2611⟩,⟨Z3799,Z6878,Z3799,Z3799⟩⟩,⟨⟨Z621,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z621,Z621⟩,⟨(R u100 Z1848 100),(R Z5537 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6368,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7202 u75 75),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z938,(R (R Z5193 u26 26) u90 90),Z938,Z938⟩,⟨(R u104 (R Z2080 u72 72) 104),Z5768,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R u126 Z3207 126),(R Z6556 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4342,Z7581,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4730 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R Z5347 u26 26) u90 90),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3641,Z6772,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z317 7),(R Z4895 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1659,(R Z5425 u93 93),Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z6148,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3833,Z6898,Z3833,Z3833⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5102 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1919 u109 109),(R (R Z5577 u93 93) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4188 u84 84) u127 127),(R (R Z7248 u28 28) u75 75),(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨Z980,Z5212,Z980,Z980⟩,⟨(R Z2160 u58 58),(R Z5787 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,(R Z6622 u116 116),Z3337,Z3337⟩,⟨(R Z4416 u93 93),Z7612,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4782 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1389,Z1389⟩,⟨(R Z2452 u127 127),Z6016,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3708,Z6809,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4942 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,Z5461,Z1729,Z1729⟩,⟨Z2735,(R Z6204 u75 75),Z2735,Z2735⟩,⟨Z3882,(R Z6992 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u80 Z800 80),(R Z5152 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u104 Z1962 104),Z5622,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3018,Z6468,Z3018,Z3018⟩,⟨(R (R Z4264 u26 26) u90 90),Z7309,(R (R Z4264 u26 26) u90 90),(R (R Z4264 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5270,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2209,(R Z5806 u127 127),Z2209,Z2209⟩,⟨Z3385,(R Z6668 u116 116),Z3385,Z3385⟩,⟨(R Z4466 u127 127),(R Z7685 u116 116),(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4806 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1458,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1458,Z1458⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,Z6836,Z3754,Z3754⟩⟩,⟨⟨Z503,Z5012,Z503,Z503⟩,⟨Z1758,Z5496,Z1758,Z1758⟩,⟨Z2836,Z6260,Z2836,Z2836⟩,⟨(R Z4038 u76 76),Z7104,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5175 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),Z5714,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),Z6510,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4292 u26 26) u90 90),(R Z7512 u28 28),(R (R Z4292 u26 26) u90 90),(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨Z1114,(R (R Z5309 u117 117) u127 127),Z1114,Z1114⟩,⟨Z2249,(R (R Z5831 u109 109) u127 127),Z2249,Z2249⟩,⟨Z3447,Z6718,Z3447,Z3447⟩,⟨(R Z4618 u127 127),(R Z7750 u28 28),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4644 u109 109),(R (R Z7757 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),(R (R Z5317 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨Z3505,Z6728,Z3505,Z3505⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4834 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2556 u117 117),Z6066,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3762,(R Z6845 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z519,(R Z5047 u117 117),Z519,Z519⟩,⟨(R Z1789 u36 36),(R Z5502 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2851,Z6280,Z2851,Z2851⟩,⟨(R (R Z4058 u26 26) u90 90),(R Z7128 u28 28),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨Z877,(R Z5181 u84 84),Z877,Z877⟩,⟨(R u71 Z2023 71),(R Z5724 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6524,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7520 u116 116),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4700,(R Z7852 u116 116),(R u65 Z26 65)⟩,⟨Z1195,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1195,Z1195⟩,⟨(R (R Z2318 u46 46) u61 61),Z5866,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3579,(R Z6755 u75 75),Z3579,Z3579⟩⟩,⟨⟨Z293,(R (R (R Z4882 u76 76) u109 109) u127 127),Z293,Z293⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5411 u26 26) u90 90) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2623,Z6116,Z2623,Z2623⟩,⟨Z3806,Z6885,Z3806,Z3806⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5546 u93 93),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2914 104),Z6380,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4156 u84 84),(R (R Z7213 u75 75) u116 116),(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩,⟨⟨Z958,(R (R Z5199 u26 26) u90 90),Z958,Z958⟩,⟨(R u57 Z2095 57),Z5774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6572,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4364,(R Z7588 u28 28),Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4758 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),(R (R Z5363 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2415,Z5986,Z2415,Z2415⟩,⟨Z3649,(R Z6796 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1692 65),(R (R Z5430 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6168,Z2670,Z2670⟩,⟨Z3859,Z6920,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5112 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R (R Z5585 u93 93) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6436,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4239 u117 117),(R (R (R Z7255 u28 28) u75 75) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R Z992 u28 28),Z5219,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2180,(R Z5793 u109 109),Z2180,Z2180⟩,⟨Z3353,Z6638,Z3353,Z3353⟩,⟨Z4430,Z7627,Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1427,(R (R Z5379 u26 26) u90 90),Z1427,Z1427⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z6026,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3716,(R Z6816 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z462,(R (R Z4947 u26 26) u90 90),Z462,Z462⟩,⟨(R u100 Z1741 100),Z5476,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2745 u61 61),(R Z6220 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z3974 u76 76),(R Z7042 u75 75),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z811,(R Z5163 u84 84),Z811,Z811⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z6486 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4276 u26 26) u90 90),Z7489,(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨Z1077,Z5279,Z1077,Z1077⟩,⟨Z2236,Z5814,Z2236,Z2236⟩,⟨Z3422,(R Z6694 u116 116),Z3422,Z3422⟩,⟨Z4570,Z7727,Z4570,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4654,(R Z7767 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2270 100),(R Z5842 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3517,Z6737,Z3517,Z3517⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1553,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),Z6078,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3778,Z6853,Z3778,Z3778⟩⟩,⟨⟨Z561,(R Z5064 u84 84),Z561,Z561⟩,⟨(R u100 Z1794 100),(R Z5508 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6352,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4124 u84 84),Z7154,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5185 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5754,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6534 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R (R Z4308 u26 26) u90 90),(R (R Z7529 u28 28) u116 116),(R (R Z4308 u26 26) u90 90),(R (R Z4308 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4708 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1206,(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),Z1206,Z1206⟩,⟨(R u126 Z2388 126),(R Z5872 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R Z6760 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R Z297 u72 72),(R Z4886 u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u30 Z1608 30),(R (R Z5415 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2652,Z6128,Z2652,Z2652⟩,⟨Z3824,Z6890,Z3824,Z3824⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1876,(R (R Z5559 u93 93) u109 109),Z1876,Z1876⟩,⟨(R u57 Z2945 57),(R Z6394 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4168 u84 84),(R Z7224 u75 75),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5203 u26 26) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R Z5779 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,Z6588,Z3322,Z3322⟩,⟨(R Z4397 u93 93),(R Z7593 u28 28),(R Z4397 u93 93),(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4762 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R (R Z5367 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2427,Z5996,Z2427,Z2427⟩,⟨Z3666,Z6802,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z340 7),Z4926,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1700 65),(R Z5435 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z6188 u75 75),Z2677,Z2677⟩,⟨Z3863,Z6960,Z3863,Z3863⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5121 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5604 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6446,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4255 u26 26) u90 90),(R Z7274 u75 75),(R (R Z4255 u26 26) u90 90),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨Z1032,(R (R Z5231 u93 93) u117 117),Z1032,Z1032⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨Z3372,(R Z6648 u116 116),Z3372,Z3372⟩,⟨Z4448,Z7631,Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5383 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2493 80),(R Z6036 u75 75),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3732,Z6823,Z3732,Z3732⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4951 u26 26) u90 90) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1749 100),(R Z5481 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2815 126),(R Z6232 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),Z7084,(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5167 u84 84) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1995 7),(R Z5646 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6496 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4280 u26 26) u90 90),Z7494,(R (R Z4280 u26 26) u90 90),(R (R Z4280 u26 26) u90 90)⟩⟩,⟨⟨Z1082,Z5293,Z1082,Z1082⟩,⟨(R Z2240 u75 75),(R Z5818 u109 109),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3428,(R Z6704 u116 116),Z3428,Z3428⟩,⟨Z4602,(R Z7735 u28 28),Z4602,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4668,(R Z7828 u116 116),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2276 100),(R Z5851 u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3524,Z6745,Z3524,Z3524⟩⟩,⟨⟨Z262,(R (R Z4867 u76 76) u127 127),Z262,Z262⟩,⟨Z1566,(R (R Z5403 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6092,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3786,Z6866,Z3786,Z3786⟩⟩,⟨⟨Z609,(R Z5071 u84 84),Z609,Z609⟩,⟨Z1817,(R Z5516 u93 93),Z1817,Z1817⟩,⟨Z2878,Z6360,Z2878,Z2878⟩,⟨(R Z4132 u84 84),(R Z7179 u75 75),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5759,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u126 Z3198 126),(R Z6546 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4318,(R Z7568 u28 28),Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4720 u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u126 Z2394 126),Z5960,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,Z6767,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z309 7),(R Z4891 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u80 Z1640 80),(R Z5422 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2660 u116 116),Z6138,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3828,Z6894,Z3828,Z3828⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z5088 u84 84) u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1893,(R Z5572 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6408,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4180 u84 84),(R Z7235 u75 75),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨Z974,(R (R (R Z5207 u26 26) u90 90) u127 127),Z974,Z974⟩,⟨Z2151,(R Z5783 u117 117),Z2151,Z2151⟩,⟨Z3328,Z6600,Z3328,Z3328⟩,⟨(R (R Z4406 u93 93) u117 117),Z7601,(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4775 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,(R (R Z5371 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2449 u109 109),Z6006,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3672,Z6806,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z5439 u117 117),Z1706,Z1706⟩,⟨(R Z2689 u36 36),(R (R Z6196 u28 28) u75 75),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3875,Z6978,Z3875,Z3875⟩⟩,⟨⟨(R u80 Z787 80),(R Z5148 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u104 Z1953 104),Z5618,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z7289 u75 75),(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩,⟨⟨Z1046,Z5263,Z1046,Z1046⟩,⟨Z2196,(R Z5801 u127 127),Z2196,Z2196⟩,⟨Z3378,Z6660,Z3378,Z3378⟩,⟨Z4459,(R Z7643 u28 28),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1449 30),(R (R Z5387 u26 26) u90 90),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2509 57),Z6048,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,Z6830,Z3738,Z3738⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4959,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),Z5489,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2826,Z6252,Z2826,Z2826⟩,⟨(R Z4014 u76 76),Z7096,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5652 u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3048 121),Z6504,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4287 u26 26) u90 90),Z7501,(R (R Z4287 u26 26) u90 90),(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨Z1105,Z5304,Z1105,Z1105⟩,⟨Z2245,(R (R Z5827 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3443,Z6713,Z3443,Z3443⟩,⟨Z4612,(R Z7740 u28 28),Z4612,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4691 u127 127),(R Z7838 u116 116),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5331 u26 26) u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),(R Z5856 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3547,(R Z6751 u75 75),Z3547,Z3547⟩⟩,⟨⟨Z269,(R Z4873 u76 76),Z269,Z269⟩,⟨Z1579,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1579,Z1579⟩,⟨(R Z2612 u116 116),(R Z6102 u75 75),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3800,(R Z6879 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z623,(R (R (R Z5075 u26 26) u84 84) u90 90),Z623,Z623⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5538 u93 93) u117 117),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6370,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4138 u84 84),(R Z7203 u75 75),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z940,(R (R (R Z5194 u26 26) u90 90) u93 93),Z940,Z940⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6560 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨Z4350,Z7584,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4732 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2406,Z5974,Z2406,Z2406⟩,⟨Z3642,Z6773,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4897 u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1663 1),(R Z5426 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z6154,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3835,(R Z6899 u116 116),Z3835,Z3835⟩⟩,⟨⟨Z705,(R (R (R Z5107 u84 84) u93 93) u109 109),Z705,Z705⟩,⟨(R Z1920 u117 117),(R Z5578 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),Z6418,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4191 u26 26) u90 90),(R (R Z7250 u28 28) u75 75),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨Z982,(R Z5214 u109 109),Z982,Z982⟩,⟨Z2163,(R Z5789 u109 109),Z2163,Z2163⟩,⟨Z3339,Z6626,Z3339,Z3339⟩,⟨(R (R Z4418 u93 93) u127 127),Z7614,(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1390 u75 75),(R (R Z5375 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6018,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3710,Z6811,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1734 u36 36),Z5468,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6206 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3883,(R (R Z6999 u28 28) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R Z5154 u84 84),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u104 Z1963 104),(R (R Z5628 u109 109) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3019 57),Z6472,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4271 u26 26) u90 90),(R Z7322 u28 28),(R (R Z4271 u26 26) u90 90),(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5272,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨Z3386,Z6670,Z3386,Z3386⟩,⟨(R Z4539 u117 117),(R Z7688 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4818 u76 76) u93 93) u109 109),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1461,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6058,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z6837 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z514,(R Z5013 u109 109),Z514,Z514⟩,⟨Z1763,(R Z5498 u127 127),Z1763,Z1763⟩,⟨Z2839,Z6262,Z2839,Z2839⟩,⟨(R Z4042 u76 76),(R Z7105 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5176 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z5715,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u127 127),Z6512,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4294 u26 26) u90 90),Z7513,(R (R Z4294 u26 26) u90 90),(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨Z1115,(R Z5311 u127 127),Z1115,Z1115⟩,⟨Z2252,(R (R Z5832 u109 109) u117 117),Z2252,Z2252⟩,⟨Z3498,Z6720,Z3498,Z3498⟩,⟨(R Z4630 u109 109),(R Z7751 u28 28),(R Z4630 u109 109),(R Z4630 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4646 u109 109) u127 127),(R Z7763 u28 28),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),(R (R Z5318 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2264 u36 36),(R Z5839 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3506,(R Z6729 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4835 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2560,Z6068,Z2560,Z2560⟩,⟨Z3763,(R (R Z6846 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z548,(R (R (R Z5057 u26 26) u84 84) u90 90),Z548,Z548⟩,⟨(R Z1790 u36 36),(R Z5503 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2857,Z6284,Z2857,Z2857⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7133 u28 28),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨Z897,(R (R Z5182 u84 84) u127 127),Z897,Z897⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5736,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6526 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4304 u26 26) u90 90),(R Z7522 u28 28),(R (R Z4304 u26 26) u90 90),(R (R Z4304 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1200,Z1200⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3591,(R Z6756 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R Z294 u72 72),(R Z4883 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5412 u26 26) u90 90) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2632,Z6120,Z2632,Z2632⟩,⟨Z3808,Z6887,Z3808,Z3808⟩⟩,⟨⟨Z652,(R (R (R Z5081 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5551 u93 93) u109 109),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6386,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4160 u84 84) u109 109),(R Z7216 u75 75),(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2112 121),(R Z5775 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6576,Z3318,Z3318⟩,⟨(R Z4366 u127 127),(R Z7589 u28 28),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4759 u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5364 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2417,Z5988,Z2417,Z2417⟩,⟨Z3651,Z6797,Z3651,Z3651⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z4919 u84 84),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R u65 Z1694 65),Z5432,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R Z6172 u75 75),Z2671,Z2671⟩,⟨Z3860,Z6948,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R (R Z5586 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6440,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4240 u117 117),(R Z7258 u75 75),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R Z994 u28 28),(R Z5221 u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2183,(R Z5794 u109 109),Z2183,Z2183⟩,⟨Z3355,Z6642,Z3355,Z3355⟩,⟨Z4434,(R Z7628 u116 116),Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5380 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2485 104),Z6028,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3719,Z6817,Z3719,Z3719⟩⟩,⟨⟨Z473,(R (R (R Z4948 u26 26) u90 90) u117 117),Z473,Z473⟩,⟨Z1743,Z5478,Z1743,Z1743⟩,⟨(R u126 Z2809 126),(R Z6224 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7043 u28 28) u75 75),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5164 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z5642 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6488 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4277 u26 26) u90 90),Z7490,(R (R Z4277 u26 26) u90 90),(R (R Z4277 u26 26) u90 90)⟩⟩,⟨⟨(R u30 Z1078 30),Z5283,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2237 u75 75),(R Z5815 u127 127),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3424,Z6698,Z3424,Z3424⟩,⟨(R Z4575 u117 117),(R Z7728 u116 116),(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4656,(R (R Z7768 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2271,(R Z5846 u127 127),Z2271,Z2271⟩,⟨Z3519,(R Z6738 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1554,(R (R Z5400 u26 26) u90 90),Z1554,Z1554⟩,⟨(R (R Z2585 u54 54) u58 58),Z6080,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,Z6855,Z3780,Z3780⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5065 u84 84) u109 109),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u100 Z1797 100),(R Z5512 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6354,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z7167,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5186 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5755,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3120 u128 128),(R Z6536 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R (R Z4310 u26 26) u90 90) u127 127),Z7561,(R (R (R Z4310 u26 26) u90 90) u127 127),(R (R (R Z4310 u26 26) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4712 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1207,(R (R Z5341 u26 26) u90 90),Z1207,Z1207⟩,⟨(R u126 Z2390 126),Z5954,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,(R Z6761 u75 75),Z3611,Z3611⟩⟩,⟨⟨Z298,(R Z4887 u76 76),Z298,Z298⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5416 u26 26) u90 90) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2655,(R Z6130 u28 28),Z2655,Z2655⟩,⟨Z3825,(R Z6891 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1879,(R (R Z5561 u93 93) u109 109),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6398,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4170 u84 84),(R (R Z7225 u75 75) u116 116),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2125 121),Z5780,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z6592,Z3323,Z3323⟩,⟨(R Z4399 u93 93),(R Z7594 u28 28),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4763 u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1363 u28 28),(R (R Z5368 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,Z5998,Z2432,Z2432⟩,⟨Z3668,Z6803,Z3668,Z3668⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u65 Z1701 65),Z5436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2679,(R Z6190 u75 75),Z2679,Z2679⟩,⟨Z3864,(R Z6961 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5126 u84 84) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5605,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4256 u26 26) u90 90),(R (R Z7281 u75 75) u116 116),(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨Z1038,(R Z5232 u93 93),Z1038,Z1038⟩,⟨Z2188,(R Z5798 u117 117),Z2188,Z2188⟩,⟨Z3373,Z6650,Z3373,Z3373⟩,⟨Z4450,(R Z7632 u116 116),Z4450,Z4450⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4793 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5384 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u104 (R u80 Z2495 80) 104),Z6038,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3733,Z6825,Z3733,Z3733⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4953,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1750 100),(R Z5485 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2816 126),Z6240,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3990 u76 76),Z7088,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z5647 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6498,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4283 u26 26) u90 90) u109 109),Z7497,(R (R (R Z4283 u26 26) u90 90) u109 109),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨(R u30 Z1087 30),Z5296,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2241 u75 75),(R Z5820 u109 109),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3430,Z6708,Z3430,Z3430⟩,⟨Z4603,(R Z7737 u28 28),Z4603,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4670 u127 127),Z7829,(R u65 Z19 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2279 100),(R Z5852 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3525,(R Z6746 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z265,(R Z4869 u76 76),Z265,Z265⟩,⟨Z1574,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1574,Z1574⟩,⟨(R Z2608 u116 116),(R Z6094 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3787,Z6868,Z3787,Z3787⟩⟩,⟨⟨Z615,(R (R Z5072 u84 84) u127 127),Z615,Z615⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5519 u93 93),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2885,(R Z6362 u28 28),Z2885,Z2885⟩,⟨(R (R Z4133 u84 84) u93 93),(R Z7184 u75 75),(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩,⟨⟨Z917,(R Z5190 u84 84),Z917,Z917⟩,⟨(R u104 Z2070 104),(R Z5760 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3204 126),(R Z6548 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4330,(R Z7576 u116 116),Z4330,Z4330⟩⟩⟩,⟨⟨⟨Z35,Z4724,Z35,Z35⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5345 u26 26) u90 90),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2401,(R Z5962 u75 75),Z2401,Z2401⟩,⟨Z3632,Z6768,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z315 7),(R Z4892 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u80 Z1649 80),(R (R Z5423 u93 93) u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2661 u116 116),Z6142,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3829,Z6895,Z3829,Z3829⟩⟩,⟨⟨(R u80 Z693 80),(R Z5089 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1895,(R Z5574 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R Z6410 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4182 u84 84),(R Z7244 u75 75),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨Z976,(R Z5208 u93 93),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5785 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3333,Z6614,Z3333,Z3333⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7603 u116 116),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4776 u76 76) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1376,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1376,Z1376⟩,⟨(R (R Z2450 u109 109) u127 127),Z6008,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3675,Z6807,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R Z2690 u36 36),(R Z6200 u75 75),(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3880,Z6988,Z3880,Z3880⟩⟩,⟨⟨(R u80 Z788 80),(R Z5150 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u104 Z1954 104),Z5620,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6460,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4262 u26 26) u90 90),(R (R Z7290 u75 75) u116 116),(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨Z1047,(R Z5267 u127 127),Z1047,Z1047⟩,⟨Z2198,(R Z5803 u117 117),Z2198,Z2198⟩,⟨Z3382,Z6664,Z3382,Z3382⟩,⟨Z4462,(R (R Z7650 u28 28) u116 116),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1450 30),(R (R Z5388 u26 26) u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,Z6832,Z3739,Z3739⟩⟩,⟨⟨Z496,Z4960,Z496,Z496⟩,⟨Z1755,Z5491,Z1755,Z1755⟩,⟨Z2827,(R Z6254 u28 28),Z2827,Z2827⟩,⟨(R Z4030 u76 76),(R Z7097 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5172 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5708,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3058 121),Z6506,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4288 u26 26) u90 90),Z7503,(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨Z1108,(R Z5306 u127 127),Z1108,Z1108⟩,⟨Z2246,(R (R Z5828 u109 109) u117 117),Z2246,Z2246⟩,⟨Z3445,(R Z6714 u75 75),Z3445,Z3445⟩,⟨Z4614,(R Z7744 u28 28),Z4614,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4692 u127 127),(R Z7840 u116 116),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2291 u76 76),(R (R Z5859 u117 117) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3550,(R Z6752 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z270,(R Z4874 u76 76),Z270,Z270⟩,⟨Z1585,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1585,Z1585⟩,⟨Z2613,(R Z6104 u75 75),Z2613,Z2613⟩,⟨Z3801,(R Z6881 u116 116),Z3801,Z3801⟩⟩,⟨⟨Z625,(R (R (R Z5077 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5542 u93 93),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6374,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R Z4140 u84 84),(R Z7204 u75 75),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z941,(R (R Z5195 u26 26) u90 90),Z941,Z941⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R (R Z6562 u28 28) u116 116),Z3231,Z3231⟩,⟨Z4352,Z7585,Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1250 57),(R (R Z5349 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3644,Z6776,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1666 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6160,Z2665,Z2665⟩,⟨Z3837,Z6900,Z3837,Z3837⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5109 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5580 u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6422,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4192 u26 26) u90 90),(R (R Z7251 u28 28) u75 75),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨Z983,Z5215,Z983,Z983⟩,⟨Z2166,(R Z5790 u109 109),Z2166,Z2166⟩,⟨Z3341,Z6628,Z3341,Z3341⟩,⟨(R (R Z4419 u93 93) u127 127),Z7615,(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4784 u26 26) u76 76) u90 90),Z87,Z87⟩,⟨(R Z1391 u75 75),(R (R Z5376 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3712,Z6812,Z3712,Z3712⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1735 u36 36),Z5470,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6208 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3884,(R Z7032 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R Z5155 u84 84),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u104 Z1965 104),(R (R Z5631 u109 109) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3020 57),Z6478,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4272 u26 26) u90 90),(R Z7359 u28 28),(R (R Z4272 u26 26) u90 90),(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5275,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2217,(R Z5810 u127 127),Z2217,Z2217⟩,⟨Z3388,Z6672,Z3388,Z3388⟩,⟨Z4548,(R Z7690 u28 28),Z4548,Z4548⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4819 u76 76) u93 93),Z194,Z194⟩,⟨(R Z1473 u61 61),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2542 121),Z6060,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3758,(R Z6839 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z515,(R Z5021 u109 109),Z515,Z515⟩,⟨Z1765,(R Z5499 u117 117),Z1765,Z1765⟩,⟨Z2840,Z6264,Z2840,Z2840⟩,⟨(R (R Z4046 u76 76) u127 127),Z7114,(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5177 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R Z5716 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z6518,Z3071,Z3071⟩,⟨(R (R Z4295 u26 26) u90 90),Z7515,(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨Z1118,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1118,Z1118⟩,⟨Z2254,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3500,Z6722,Z3500,Z3500⟩,⟨(R Z4632 u109 109),(R (R Z7752 u28 28) u116 116),(R Z4632 u109 109),(R Z4632 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31148 ok31148)
