import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523944) (lf 1130534362850115672) (lf 57349)) (node (lf 88253503491431971867082756) (lf 116553870114856) (lf 91264834388006) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 8043645207327418089526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175186096) (lf 9150666049822886068324) (lf 16175186096) (lf 16175186096))) (node (node (lf 900799099506311300) (lf 117657073008698) (lf 792708305905909768) (lf 900799099506311300)) (node (lf 3288719399) (lf 1144030862041055272) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 1035940071326974010) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204511772862) (lf 1130522263121756172) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 5570224147) (lf 1117015862219309152) (lf 855760900383555596) (lf 5570224147)) (node (lf 136902151184567) (lf 9371810775139363586092) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 8855401031261475225664) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260715) (lf 1130500273828397082) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769747) (lf 963856087936090140) (lf 747682203089240090) (lf 87421711769747)) (node (lf 55531042086981) (lf 954873077803057204) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 9371981929517390020684) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 1130534359494672422) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335429) (lf 9060171828) (lf 5682272789415183171592) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1026920777309929512) (lf 909823887121399856) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 9371864823832450269238) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 137997836353544) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 139647037456442) (lf 7969876220142187741192) (lf 95118293082253)) (node (lf 62126769446953) (lf 1117015860944044072) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401623) (lf 1117010363385823290) (lf 5973401623) (lf 5973401623)) (node (lf 3211529) (lf 138001058529300) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 136348770959466) (lf 738671705165398036) (lf 10537312403)) (node (lf 434205) (lf 9371909854331165917228) (lf 434205) (lf 434205)) (node (lf 8265136760400524181660) (lf 9372026958916594040896) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277119) (lf 137999849668640) (lf 3277119) (lf 3277119))) (node (node (lf 2214830093) (lf 8486403079600620503068) (lf 7969903251635556663322) (lf 2214830093)) (node (lf 125908377182341) (lf 1144030862041055284) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121016393) (lf 9371954912317672259668) (lf 8121016393) (lf 8121016393)) (node (lf 3416479) (lf 1103489672657010736) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 123154631229492) (lf 693629114103578632) (lf 2483101701)) (node (lf 3288670245) (lf 900825483422728232) (lf 972881979022819390) (lf 3288670245)) (node (lf 647239) (lf 8855446061760190873654) (lf 647239) (lf 647239)) (node (lf 8523800631) (lf 137997836664840) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 1008918476045942860) (lf 7231790286609372577804) (lf 647199)) (node (lf 3557187619) (lf 900814488306352172) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 1117018059967332410) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 137998775877654) (lf 3178773) (lf 3178773))) (node (node (lf 12282224791) (lf 1080949679992406044) (lf 693636808134836246) (lf 12282224791)) (node (lf 140200686117023) (lf 100059450884148) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332287299617) (lf 8265123239698251857992) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 138003205521440) (lf 3342667) (lf 3342667))) (node (node (lf 253979) (lf 8412724189696705167388) (lf 118753161953312) (lf 253979)) (node (lf 44535120453701) (lf 1026943867054456884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 9371954913417183887446) (lf 1957999) (lf 1957999)) (node (lf 900805696709787676) (lf 138002266783818) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 6272640657369000624136) (lf 1105927)) (node (lf 1417261) (lf 109958276907048) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 1080969471201902650) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905775325369) (lf 1103473177566429196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 1117010364661170262) (lf 738667307118886924) (lf 3288473613)) (node (lf 105015777091735) (lf 963864884029112364) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 8486403099391829803072) (lf 14564384969) (lf 14564384969)) (node (lf 3178785) (lf 137998776188950) (lf 3178785) (lf 3178785))) (node (node (lf 101165137297544) (lf 963856087936040988) (lf 765694405394120726) (lf 101165137297544)) (node (lf 12953518256) (lf 131948912001076) (lf 12953518256) (lf 12953518256)) (node (lf 1035953273856082082) (lf 9371981927318366765128) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277145) (lf 134701180911652) (lf 3277145) (lf 3277145))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 7010528451209908797478) (lf 2886000675)) (node (lf 5973352521) (lf 1117024657037197364) (lf 5973352521) (lf 5973352521)) (node (lf 132507192058063) (lf 1035947768177016922) (lf 132507192058063) (lf 132507192058063)) (node (lf 105562444922920) (lf 1103500669115629636) (lf 105562444922920) (lf 105562444922920))))) (node (node (node (node (lf 548869) (lf 94567060111404) (lf 630578716770140168) (lf 548869)) (node (lf 94569074278532) (lf 125351036878888) (lf 855785095679164458) (lf 94569074278532)) (node (lf 120410416455883) (lf 864791191127326774) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1117024657037197418) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 123151745236999) (lf 101164197134344) (lf 352267)) (node (lf 4228243499) (lf 1035945568885194792) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 963886874261880890) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 1130488178797658132) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 125353654567012) (lf 972854491232206860) (lf 14161191059)) (node (lf 4228341803) (lf 8486403088396713525292) (lf 4228341803) (lf 4228341803)) (node (lf 9224362949183415074970) (lf 9371927879724791709760) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 1130507970409906202) (lf 3244337) (lf 3244337))) (node (node (lf 711654513434574986) (lf 1035913683047759900) (lf 84667093221402) (lf 711654513434574986)) (node (lf 112713432342723) (lf 1026930672914726964) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 8265105231896812109908) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 1130507971483648042) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 105557411659787) (lf 7231799291609604079624) (lf 1335431)) (node (lf 100066766635142) (lf 109955995090984) (lf 104465953243198) (lf 100066766635142)) (node (lf 120960038027460) (lf 9371900852629469298742) (lf 120960038027460) (lf 120960038027460)) (node (lf 1728691) (lf 1130494775062216712) (lf 1728691) (lf 1728691))) (node (node (lf 112711552966797) (lf 1026926277485690944) (lf 1071931485487415304) (lf 112711552966797)) (node (lf 91882494649641645491159056) (lf 1144039658134208552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5839052823) (lf 1035947767908483130) (lf 5839052823) (lf 5839052823)) (node (lf 3326217) (lf 1130511268542185492) (lf 3326217) (lf 3326217))) (node (node (lf 14295408773) (lf 1144050653854679160) (lf 855765297221861396) (lf 14295408773)) (node (lf 69823350956091) (lf 9150566939844758159404) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523620439) (lf 7896161336625625464904) (lf 8523620439) (lf 8523620439)) (node (lf 3195205) (lf 138000520839200) (lf 3195205) (lf 3195205))) (node (node (lf 86321998758028) (lf 8265096193911231774748) (lf 765703198936973344) (lf 86321998758028)) (node (lf 8412670170696942895236) (lf 1035945568885194804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584129097) (lf 9150666041026793046100) (lf 7584129097) (lf 7584129097)) (node (lf 3441023) (lf 1130514568956166192) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 131950724382772) (lf 747672307484590088) (lf 4630618117)) (node (lf 58827026571307) (lf 1035933474257109032) (lf 972881979022901310) (lf 58827026571307)) (node (lf 15973605578) (lf 1035927976967716918) (lf 15973605578) (lf 15973605578)) (node (lf 17114800375) (lf 1103500665089097736) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 7969660049559096819724) (lf 1187975)) (node (lf 12282388627) (lf 1008900880973856812) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 1117019159478976570) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 1130494776001740822) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 7084324429206577840156) (lf 7453178242589612261398) (lf 118209782145171)) (node (lf 139650863194270) (lf 100062672109620) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843416) (lf 9371927884122838220872) (lf 1843416) (lf 1843416)) (node (lf 3211601) (lf 1103478676735262756) (lf 3211601) (lf 3211601))) (node (node (lf 10671579287) (lf 9150611967044938924060) (lf 828753601907441700) (lf 10671579287)) (node (lf 48933703852103) (lf 1117015860944044084) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574823) (lf 9150621006130030886998) (lf 69826572574823) (lf 69826572574823)) (node (lf 1026906486276390940) (lf 138003206307928) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 581639) (lf 1116992772206690358) (lf 7231871349203642138632) (lf 581639)) (node (lf 24741897609229) (lf 954875276826345512) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 954873077803057210) (lf 6107619411) (lf 6107619411)) (node (lf 136905573990584) (lf 1130500272888872972) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5435957257) (lf 1008926172627337306) (lf 855760899175350284) (lf 5435957257)) (node (lf 105015642841239) (lf 1035922479140782124) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 9371846814931498893376) (lf 15101272277) (lf 15101272277)) (node (lf 3326241) (lf 137998776270870) (lf 3326241) (lf 3326241))) (node (node (lf 118759605059720) (lf 1035913683047710748) (lf 101165136658454) (lf 118759605059720)) (node (lf 5033746499) (lf 918839882200645684) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 9150666034429723279432) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211615) (lf 1130534359360454692) (lf 3211615) (lf 3211615))) (node (node (lf 15235063971) (lf 1008900880973791272) (lf 8781442903887011250214) (lf 15235063971)) (node (lf 119310502109321) (lf 900819985864540214) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436235982) (lf 1080983764853407834) (lf 131957436235982) (lf 131957436235982)) (node (lf 117657073008680) (lf 16844980294) (lf 117657073008680) (lf 117657073008680))))) (node (node (node (node (lf 548875) (lf 981879286095626284) (lf 630578719991365640) (lf 548875)) (node (lf 1368103) (lf 136347495333928) (lf 909820588586516522) (lf 1368103)) (node (lf 981896882577490058) (lf 8486403093894271664182) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 1130480481410842632) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 126452897726522) (lf 1071957875511640072) (lf 1400971)) (node (lf 7449600047) (lf 1026940568519524392) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 1117009263874179130) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 1130493676355878932) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 126453166194790) (lf 675621313334919188) (lf 12013756563)) (node (lf 532539) (lf 8855355984270085161004) (lf 532539) (lf 532539)) (node (lf 14832853197) (lf 8486529200181396406336) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 1130514567479771162) (lf 3473717) (lf 3473717))) (node (node (lf 981871590588432522) (lf 1144000075715264540) (lf 7010510430214329516058) (lf 981871590588432522)) (node (lf 125908377182403) (lf 1144024264971190324) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 9150548947436481200212) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 1130514568553513002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 116557292929076) (lf 7969669054559328321544) (lf 1597579)) (node (lf 1035927981061849222) (lf 119852807700520) (lf 1071961177267748926) (lf 1035927981061849222)) (node (lf 1695823) (lf 9371909859828724056118) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1130500272620437512) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980976582794) (lf 963880280480464968) (lf 5682263784414951669772) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 1144040757645852712) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254427492562) (lf 1144034160575987770) (lf 135254427492562) (lf 135254427492562)) (node (lf 3260685) (lf 1130514567077117972) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856606773254) (lf 819740897712603164) (lf 747678906701889556) (lf 10256632915856606773254)) (node (lf 69823216705583) (lf 8486529189186280128556) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153246644708950046) (lf 8855392028460266979400) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3227975) (lf 138001460477984) (lf 3227975) (lf 3227975))) (node (node (lf 120956816359564) (lf 9150548916650155622428) (lf 96761721258016) (lf 120956816359564)) (node (lf 47833655337027) (lf 1144031961552699444) (lf 47833655337027) (lf 47833655337027)) (node (lf 6778593321) (lf 8855419057754612645974) (lf 6778593321) (lf 6778593321)) (node (lf 85771235426332) (lf 1130522265537675312) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 11074084997) (lf 139647037456436) (lf 74772159660040) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1144019866924613672) (lf 118753162035270) (lf 90067113590792198824411146)) (node (lf 62127843418185) (lf 918839882200645690) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 1130484879725854732) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 981902375839809622) (lf 6051225687487578062860) (lf 1695883)) (node (lf 1499191) (lf 1080958476085526572) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1117024657037197370) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 1130500273559961622) (lf 3293463) (lf 3293463))) (node (node (lf 14563860629) (lf 8264916049926136627228) (lf 82468741054486) (lf 14563860629)) (node (lf 4362592305) (lf 109955995090996) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 8486529204579442917448) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 1103486373316771876) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 9371981903129110954012) (lf 828755800930730020) (lf 53330676293661)) (node (lf 48933166964745) (lf 1117018059967332404) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 9372026971011221946454) (lf 69826572574767) (lf 69826572574767)) (node (lf 94567060045864) (lf 1130514569895690302) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1122313) (lf 105557411708939) (lf 7969741112153366380552) (lf 1122313)) (node (lf 95119232770189) (lf 1035940071326973992) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1026930672914726970) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 1103489670241091596) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 119856096428122) (lf 6272640659568023879692) (lf 9731940489)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930377) (lf 8265096213702441074752) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211559) (lf 134700509429786) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 1144000075715215388) (lf 7453340372176197894166) (lf 50029725442067)) (node (lf 15235326147) (lf 1008911876090232884) (lf 15235326147) (lf 15235326147)) (node (lf 134155788124324) (lf 8265105227498765598796) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342687) (lf 138001058676774) (lf 3342687) (lf 3342687))) (node (node (lf 12013887651) (lf 1080958476085461032) (lf 909828290939273254) (lf 12013887651)) (node (lf 118760746287240) (lf 1008906378532044854) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 8486529217773582450784) (lf 1974385) (lf 1974385)) (node (lf 123154631229480) (lf 134703731048522) (lf 123154631229480) (lf 123154631229480))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958477897957420) (lf 828743704423596040) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 900819985864507432) (lf 972878686393663536) (lf 30239724199971)) (node (lf 44535388921869) (lf 8265060179407863906358) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1130485978969063432) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 131950724382778) (lf 8781505937789120135176) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1144034160575987752) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1026938369496236090) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 1130496974890811412) (lf 3482023) (lf 3482023))) (node (node (lf 46732801187861) (lf 1144040758250029158) (lf 828747003763834900) (lf 46732801187861)) (node (lf 532533) (lf 9150539918246993887276) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 9371981922920320254016) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 1130534358689366042) (lf 3408183) (lf 3408183))) (node (node (lf 2214830107) (lf 8486367050803601473564) (lf 101165405093914) (lf 2214830107)) (node (lf 117111478853765) (lf 1008922871206674484) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040425) (lf 8412724220483030745172) (lf 6913040425) (lf 6913040425)) (node (lf 3506553) (lf 1130534359763107882) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861556) (lf 6272586614173472079880) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 7114014760) (lf 12348686406) (lf 26940786663433)) (node (lf 7449747535) (lf 981884781439172662) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 1130507969201946632) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 1117002667811340360) (lf 6272559594774731063308) (lf 253963)) (node (lf 131953275011216) (lf 1144046255204073512) (lf 131953275011216) (lf 131953275011216)) (node (lf 135254427492502) (lf 1117015860944044090) (lf 135254427492502) (lf 135254427492502)) (node (lf 3244303) (lf 1130534358286712852) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 981870486713860124) (lf 81369229738004) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 1035922479409578028) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 8486466154184659615816) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 138002265882656) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 981870487788011548) (lf 12348686368) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 119853881704500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120770601) (lf 8486511197877514797142) (lf 8120770601) (lf 8120770601)) (node (lf 85770967138332) (lf 138001864130628) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 828752500516749320) (lf 13221601413)) (node (lf 94569476931722) (lf 981894675969933352) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 1008911876090232890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 134699569905676) (lf 16577781943) (lf 16577781943))) (node (node (lf 927828394321723526) (lf 1035945571099918422) (lf 7010456379322219577356) (lf 927828394321723526)) (node (lf 11437512780695877238806) (lf 8412535047308448284716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 7822320312737077985344) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 1130507970141470742) (lf 3244315) (lf 3244315))) (node (node (lf 12416360585) (lf 85765799706652) (lf 747680006213517334) (lf 12416360585)) (node (lf 106115691389105) (lf 123151745237044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 9371972920119112007752) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 134701180829732) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516225552) (lf 9372026939125384740892) (lf 101166076182564) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 1144040757645852724) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 1008926170412744794) (lf 69826438324271) (lf 69826438324271)) (node (lf 9328558120) (lf 1130534361105285182) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 9740205152082650513412) (lf 116557292929082) (lf 7010528434717234380808) (lf 9740205152082650513412)) (node (lf 96768634470540) (lf 1008922871206674472) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 1117002666804314170) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 1130514566540247052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1204243) (lf 1144034161448697946) (lf 855785093665898508) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9150593986187843240136) (lf 9371900858127027437632) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326247) (lf 1103473178505953306) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 9371765730346996776988) (lf 909809593470238742) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1080969471201902644) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 8486511192379956658252) (lf 7449927751) (lf 7449927751)) (node (lf 3441003) (lf 137999849930790) (lf 3441003) (lf 3441003))) (node (node (lf 29140078370853) (lf 3892740136) (lf 855775193363628070) (lf 29140078370853)) (node (lf 58829040083011) (lf 1144014369366425654) (lf 58829040083011) (lf 58829040083011)) (node (lf 7583965233) (lf 9372063005305799114848) (lf 7583965233) (lf 7583965233)) (node (lf 126450682626059) (lf 1130534361910591562) (lf 126450682626059) (lf 126450682626059)))))) (node (node (node (node (node (lf 90117) (lf 136348770959400) (lf 5460866824533992112136) (lf 90117)) (node (lf 88255274378863047984037892) (lf 117653515960360) (lf 972868784883286054) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 8265006136212335362102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974448) (lf 1117019159479009382) (lf 1974448) (lf 1974448))) (node (node (lf 1138699) (lf 119855827861562) (lf 7453277314084833198088) (lf 1138699)) (node (lf 4228259887) (lf 981902372551442472) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 112157300195386) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204511707326) (lf 1130534357749841932) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10134659219) (lf 1144037459715145824) (lf 76971183226892) (lf 10134659219)) (node (lf 16711622839) (lf 7822320301741961707564) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820241098) (lf 9371909865326282195008) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309867) (lf 134702523695130) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 981870486714007580) (lf 765696601867157530) (lf 120407194837147)) (node (lf 97926090784102505085681668) (lf 963880277192015924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 9150666036628746534988) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457393) (lf 1130500274902138922) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597573) (lf 3892740107) (lf 6124994647185017716744) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1035927976698888232) (lf 972874282441506864) (lf 88859811120685952419553286)) (node (lf 112713566560397) (lf 8265096208204882935862) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 1103472077786349576) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 139647305891898) (lf 909801896486158344) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 1035953265466703912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1144031961552699450) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1103486372243030036) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 139647305891946) (lf 747678904554356756) (lf 14295408787)) (node (lf 368669) (lf 8486484153190006341676) (lf 368669) (lf 368669)) (node (lf 6510305367) (lf 9372062987713613070400) (lf 6510305367) (lf 6510305367)) (node (lf 3309887) (lf 134701583253536) (lf 3309887) (lf 3309887))) (node (node (lf 1946329101) (lf 9150485866255372320796) (lf 972862187813601306) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 981902372551442484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016361) (lf 8486529211176512684116) (lf 8121016361) (lf 8121016361)) (node (lf 3359103) (lf 134701986136112) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 125353386082356) (lf 7453178234893030866952) (lf 4630585349)) (node (lf 2751766537) (lf 963875879145439272) (lf 1071961172301365310) (lf 2751766537)) (node (lf 7449731143) (lf 9150593966940080570422) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 1130514566271811592) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1117004867103031372) (lf 666609715362562060) (lf 647215)) (node (lf 3959873587) (lf 954857684640104492) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1144039658134208570) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 1103472078725873686) (lf 3195157) (lf 3195157))) (node (node (lf 14429708439) (lf 1116978477548240924) (lf 6125012669280108625942) (lf 14429708439)) (node (lf 140200551833759) (lf 900819985864507444) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101296856) (lf 8412697192288196706376) (lf 15101296856) (lf 15101296856)) (node (lf 3391821) (lf 138004682096672) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 111056043720736) (lf 4228112407)) (node (lf 48933166964805) (lf 1035951066443415604) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 8486529212276024311894) (lf 62129856929895) (lf 62129856929895)) (node (lf 954848891969896476) (lf 16443179088) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 6494001586253917896712) (lf 73735)) (node (lf 26941055131685) (lf 1080973869248479272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1116998268757737530) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 1130494775330652172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 747674506507845644) (lf 5435957261)) (node (lf 101717107859607) (lf 981879282807029804) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 900825485704495168) (lf 16711885015) (lf 16711885015)) (node (lf 3211553) (lf 1103492969447112726) (lf 3211553) (lf 3211553))) (node (node (lf 118757323341960) (lf 981870486713958428) (lf 792716003158392854) (lf 118757323341960)) (node (lf 1597507) (lf 136347495383092) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1080973869248757832) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 137999715794980) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 900814488306286632) (lf 7453250308979743342630) (lf 11208532131)) (node (lf 48933703852041) (lf 1144046255204073524) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 8855473103149164445786) (lf 140203907735759) (lf 140203907735759)) (node (lf 109960491499560) (lf 1130534361507938372) (lf 109960491499560) (lf 109960491499560))))) (node (node (node (node (lf 548871) (lf 94567328546860) (lf 6124949611188743929864) (lf 548871)) (node (lf 125355869642914) (lf 126450682724392) (lf 101166478917674) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 7822320307239519846454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 1144050653250650218) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 614411) (lf 123154362794042) (lf 909828288926007304) (lf 614411)) (node (lf 7449468971) (lf 1117010363385823272) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1008922871206674490) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 134700106776596) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 1080989264223535204) (lf 5682272796012252938260) (lf 10403111059)) (node (lf 4228341787) (lf 8855337969871575646252) (lf 4228341787) (lf 4228341787)) (node (lf 1126020317460381850) (lf 8412724209487914467392) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260721) (lf 1103489671180615706) (lf 3260721) (lf 3260721))) (node (node (lf 8043492070650799079562) (lf 85769020981276) (lf 972862187813208090) (lf 8043492070650799079562)) (node (lf 117111478853827) (lf 1035937872303685684) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857387704486) (lf 8412679184486756958292) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424627) (lf 1130511270018580522) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 105562444922932) (lf 675614715594063880) (lf 1597575)) (node (lf 126455045701766) (lf 112155286781992) (lf 909831590682116158) (lf 126455045701766)) (node (lf 112713499443340) (lf 8043744286519220420662) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056518695862450) (lf 1103475376321282056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6346382602072256233604) (lf 1035933476740448320) (lf 909801896888844296) (lf 6346382602072256233604)) (node (lf 91882494649641645356941328) (lf 126450951569448) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 65426780905495) (lf 119853881704506) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 134700107087892) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 1144050654123114616) (lf 81368558338068) (lf 954848892909928580)) (node (lf 35738356211759) (lf 9371927868729675431980) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510272543) (lf 8265096218100487585864) (lf 6510272543) (lf 6510272543)) (node (lf 3227973) (lf 16443179040) (lf 3227973) (lf 3227973))) (node (node (lf 120956816408724) (lf 8412670146501176623132) (lf 101166210138144) (lf 120956816408724)) (node (lf 8412670172895966150788) (lf 117654858416180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584129065) (lf 8265123247394833252438) (lf 7584129065) (lf 7584129065)) (node (lf 85770966892555) (lf 134701986218032) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 4630683653) (lf 136348502523956) (lf 101164196823048) (lf 4630683653)) (node (lf 58827831877675) (lf 105560230330408) (lf 107757508804676) (lf 58827831877675)) (node (lf 53331750412361) (lf 9371981917422762115126) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 1130522262853320712) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 8781316788803793485836) (lf 1302673)) (node (lf 100067571941522) (lf 1026915279751774252) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 1144040757645852730) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 1103475377260806166) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551422750854) (lf 7822194192156302082076) (lf 693636811356061718) (lf 7896026205551422750854)) (node (lf 1144019871287656606) (lf 1080963973643681844) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101296856) (lf 8486511190180933402696) (lf 15101296856) (lf 15101296856)) (node (lf 3244369) (lf 1130500274499485732) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 1035913683316555804) (lf 747687702794911780) (lf 12819095707)) (node (lf 5436416071) (lf 1144037459110920244) (lf 5436416071) (lf 5436416071)) (node (lf 62129856897103) (lf 9371981935014948159574) (lf 62129856897103) (lf 62129856897103)) (node (lf 1035913685531148316) (lf 138004682702958) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 747672309632122888) (lf 1122439)) (node (lf 26941055082509) (lf 981896874993221672) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 963880277192015930) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 134702523580428) (lf 2089211) (lf 2089211))) (node (node (lf 3288604689) (lf 1035947770123173978) (lf 76970511826956) (lf 3288604689)) (node (lf 100617327796375) (lf 1080958476085575724) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 8265060184905422045248) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195173) (lf 1103500666028621846) (lf 3195173) (lf 3195173))) (node (node (lf 118759605043336) (lf 85769020932124) (lf 909828289865531414) (lf 118759605043336)) (node (lf 6644359235) (lf 954868679756480564) (lf 6644359235) (lf 6644359235)) (node (lf 134155788370116) (lf 9372026963314640552008) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244383) (lf 1130496976098770982) (lf 3244383) (lf 3244383))) (node (node (lf 11476983971) (lf 1026915279751708712) (lf 855785095410728998) (lf 11476983971)) (node (lf 14497161412) (lf 918834384642457654) (lf 14497161412) (lf 14497161412)) (node (lf 139654084813006) (lf 1144034160576118874) (lf 139654084813006) (lf 139654084813006)) (node (lf 119855827861544) (lf 134704670638150) (lf 119855827861544) (lf 119855827861544))))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 5534689829625983565832) (lf 286739)) (node (lf 30239321546787) (lf 139646432870440) (lf 7969903260431649685546) (lf 30239321546787)) (node (lf 981897982089117834) (lf 9150485880549023481910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 1103463281693196296) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 126453166161978) (lf 855758700689211400) (lf 1663115)) (node (lf 1450033) (lf 1035947767908483112) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 1144030862041055290) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 1103473178103300116) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 1080990363735162982) (lf 6051225691885624573972) (lf 14161240211)) (node (lf 483381) (lf 9150503889449974857772) (lf 483381) (lf 483381)) (node (lf 14832853149) (lf 9371972915721065496640) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 137999044706330) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 7379562406379015110684) (lf 747682205236772890) (lf 1286173)) (node (lf 117111747322053) (lf 981896874993221684) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584145509) (lf 9371909876321398472788) (lf 7584145509) (lf 7584145509)) (node (lf 3375481) (lf 138000118448170) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 116557561364532) (lf 693629111553441800) (lf 1335443)) (node (lf 26940786663461) (lf 123151745237032) (lf 107764488126532) (lf 26940786663461)) (node (lf 5436465227) (lf 8265123229802647207990) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 134702523547656) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 981894679258415176) (lf 666609712812425228) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 131948912394280) (lf 132504104607889) (lf 132504104607889)) (node (lf 118761685926038) (lf 1035951066443415610) (lf 118761685926038) (lf 118761685926038)) (node (lf 3326221) (lf 134700107169812) (lf 3326221) (lf 3326221))) (node (node (lf 10256777031044682629126) (lf 85765799608348) (lf 101165002440724) (lf 10256777031044682629126)) (node (lf 69823216672815) (lf 8855464070661142249516) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913288357932333383710) (lf 9150539933640156676168) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3260743) (lf 134703328296992) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 9371909845535072895004) (lf 104465953177632) (lf 1302559)) (node (lf 47834058006599) (lf 1008926169741606964) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121098313) (lf 9150566962934502342742) (lf 8121098313) (lf 8121098313)) (node (lf 85770967089180) (lf 1130534360165761072) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 13221568645) (lf 100064618299446) (lf 6125057697579801018376) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 918844280247222312) (lf 130849266335814) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 954868679756480570) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 1103464381473275916) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 6125012663782550487052) (lf 1302663)) (node (lf 34638307581975) (lf 1116987273641361452) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 1144046255204073530) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326231) (lf 134702523662358) (lf 3326231) (lf 3326231))) (node (node (lf 12416376969) (lf 8412490002516081475612) (lf 738672807629848598) (lf 12416376969)) (node (lf 4362592289) (lf 116553870164020) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 1026930673317609544) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 1130507971080994852) (lf 3375445) (lf 3375445))) (node (node (lf 10625612834976808796176) (lf 1080949679992946716) (lf 828759099465662500) (lf 10625612834976808796176)) (node (lf 4899528713) (lf 1144039658134208564) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324327) (lf 9372062999808240975958) (lf 69826438324327) (lf 69826438324327)) (node (lf 94560953106443) (lf 138001460625470) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 9740061023700435124228) (lf 105562444922938) (lf 8781397851398063046664) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1080976068271767592) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1035937872303685690) (lf 14698602707) (lf 14698602707)) (node (lf 16779215068) (lf 1130511268005314572) (lf 16779215068) (lf 16779215068))) (node (node (lf 11879456909) (lf 1080983766665396314) (lf 828753600296828940) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 954868681233039424) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 137999044313114) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 855766397941694486) (lf 50031738724379)) (node (lf 14161633475) (lf 1026926274868150324) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 9150548943038434689100) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 1130507971215212582) (lf 3514795) (lf 3514795))) (node (node (lf 15235113123) (lf 1116987273641295912) (lf 101166210482214) (lf 15235113123)) (node (lf 14497161352) (lf 1026920777309962294) (lf 14497161352) (lf 14497161352)) (node (lf 7584211025) (lf 9150612004428334268512) (lf 7584211025) (lf 7584211025)) (node (lf 125353386082344) (lf 138002265931850) (lf 125353386082344) (lf 125353386082344))))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 7231790284410349322248) (lf 1106053)) (node (lf 56628540137507) (lf 918834384642424872) (lf 855780691592855600) (lf 56628540137507)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1103466580228128776) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 136348502523962) (lf 882780298453483528) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 1026943867054456872) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834291348) (lf 1035945568885194810) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 1103478675661520916) (lf 3514795) (lf 3514795))) (node (node (lf 46732801122309) (lf 1144040757645852683) (lf 7010456383720266088468) (lf 46732801122309)) (node (lf 532525) (lf 8043744281021662281772) (lf 532525) (lf 532525)) (node (lf 14832804045) (lf 1080969471202246720) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 134701180551200) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 864776897476165660) (lf 855768596964950042) (lf 15944730714125)) (node (lf 125907571875973) (lf 1035944469373550644) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098343) (lf 8486511196778003169364) (lf 8121098343) (lf 8121098343)) (node (lf 3539321) (lf 134702523875376) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 119852807651339) (lf 828747002958528520) (lf 1089541)) (node (lf 3288670247) (lf 131948912001064) (lf 118759604551750) (lf 3288670247)) (node (lf 5302214727) (lf 8855419040162426601526) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1103489669972656136) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1117002668079775816) (lf 6493920523659648335884) (lf 385035)) (node (lf 131954281685136) (lf 1144050653250650152) (lf 131954281685136) (lf 131954281685136)) (node (lf 135254360342678) (lf 1144037459110920250) (lf 135254360342678) (lf 135254360342678)) (node (lf 3260687) (lf 1103466581167652886) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 1008892084880736284) (lf 909808493958610964) (lf 10671546515)) (node (lf 96114251522628260181950494) (lf 9150620983040286703660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510288977) (lf 8855401035659521736776) (lf 6510288977) (lf 6510288977)) (node (lf 3195211) (lf 16442327072) (lf 3195211) (lf 3195211))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 104458973855776) (lf 270367)) (node (lf 98531217821735768226848774) (lf 1080983764853276724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1008923971389489238) (lf 61030076604459) (lf 61030076604459)) (node (lf 85765799510027) (lf 16443179078) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 11074183301) (lf 963870384875814966) (lf 7010501413119470108680) (lf 11074183301)) (node (lf 11544125578) (lf 1008916274136809512) (lf 11544125578) (lf 11544125578)) (node (lf 101553901283135817486237712) (lf 1026926274868150330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 137998104789004) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1035945568885194763) (lf 693631313126834188) (lf 1187857)) (node (lf 105015777091763) (lf 8486322023603420708908) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384981) (lf 8043681241621995257920) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 1103489670912180246) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 864776894657495068) (lf 7969741119849947774998) (lf 14563844233)) (node (lf 106115624272048) (lf 125351036928052) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1035937872572366920) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 137999715713060) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 94561490010152) (lf 101166076264484) (lf 1335331)) (node (lf 5973286981) (lf 131948912394292) (lf 5973286981) (lf 5973286981)) (node (lf 110621361578709332567638062) (lf 8855446081551400173658) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 100064886702120) (lf 138001863196740) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 9740205152083120300038) (lf 116557561364538) (lf 765686708141637640) (lf 9740205152083120300038)) (node (lf 95119165653132) (lf 1026937269984591912) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 1144024264971190330) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 134699570298892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 882806691430170636) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8412580083304722071596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8043744292016778559552) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 1130494776270176282) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 864776894657544220) (lf 7969903249436533407766) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1116998268757737524) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 9150593979034708475980) (lf 7449927719) (lf 7449927719)) (node (lf 3457387) (lf 1130514568285077542) (lf 3457387) (lf 3457387))) (node (node (lf 55528357437477) (lf 105557411659816) (lf 7453340380972290916390) (lf 55528357437477)) (node (lf 58829979623499) (lf 7379562420672666271798) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792661942320) (lf 8855473108646722584676) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 126453166161960) (lf 134704670638160) (lf 126453166161960) (lf 126453166161960)))))) (node (node (node (node (node (lf 155653) (lf 139647037456424) (lf 5534653800828964536328) (lf 155653)) (node (lf 125905692565667) (lf 119852807651368) (lf 8781559997477323096102) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 8412580088802280210486) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 9150666050922397696102) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 119852807700491) (lf 855785093397463048) (lf 106507)) (node (lf 7449485359) (lf 1008923970718318632) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1117004865827602490) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 1103464382010146836) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 1144037459983581280) (lf 1071933684510670860) (lf 10403094675)) (node (lf 16711688377) (lf 8265042159511796252716) (lf 16711688377) (lf 16711688377)) (node (lf 1126020867820241050) (lf 8265123235300205346880) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178801) (lf 138001058578458) (lf 3178801) (lf 3178801))) (node (node (lf 120407060603027) (lf 1008892084880883740) (lf 101165404782618) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 981894675969933364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 9372062994310682837068) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 134702523826218) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 9328607284) (lf 6272568599774962565128) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1144014369366392872) (lf 1071953475720052784) (lf 88859811120685952352403462)) (node (lf 121509793849485) (lf 8412670160794827784246) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 1130493675550572552) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 900825487650652224) (lf 74772159971336) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 1080989262411497512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151175) (lf 1008926169741606970) (lf 5839151175) (lf 5839151175)) (node (lf 3260681) (lf 1130507970007253012) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 1117024658312331376) (lf 765693303332274196) (lf 10537312389)) (node (lf 1564735) (lf 981879283881033772) (lf 1564735) (lf 1564735)) (node (lf 8523620443) (lf 8265060189303468556360) (lf 8523620443) (lf 8523620443)) (node (lf 3350935) (lf 138000118136864) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8265060165114212745244) (lf 747687700647411744) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 1008923970718318644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912811049) (lf 9150611997831264501844) (lf 6912811049) (lf 6912811049)) (node (lf 3383707) (lf 138000521019440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 126452897726516) (lf 693629114774667272) (lf 1409392645)) (node (lf 3288670217) (lf 1008911876090232872) (lf 909831583702794302) (lf 3288670217)) (node (lf 909391) (lf 9371954895824997842998) (lf 909391) (lf 909391)) (node (lf 7986798647) (lf 134699301863432) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 7453151215494289850380) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 963864884029063212) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 126450951569466) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227925) (lf 1130493676490096662) (lf 3227925) (lf 3227925))) (node (node (lf 14429905047) (lf 774704901304713244) (lf 7010456384819777716246) (lf 14429905047)) (node (lf 105565935550622) (lf 963870381587218484) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101296856) (lf 8486484168583169130568) (lf 15101296856) (lf 15101296856)) (node (lf 3457357) (lf 1130494776941264932) (lf 3457357) (lf 3457357))) (node (node (lf 253975) (lf 9371954881531346681884) (lf 118753162035232) (lf 253975)) (node (lf 4899528773) (lf 123152416636980) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574827) (lf 9150611998930776129622) (lf 69826572574827) (lf 69826572574827)) (node (lf 963856091224653852) (lf 16845832272) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 188423) (lf 100064887128118) (lf 828753600028393480) (lf 188423)) (node (lf 3288703019) (lf 1117002666804314152) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 1144019866924613690) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 1130496974353940492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731785) (lf 1144031962425442390) (lf 765688905285763084) (lf 2214731785)) (node (lf 135802102669479) (lf 1008900880973905964) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 8855337980866691924032) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244321) (lf 1130514567211335702) (lf 3244321) (lf 3244321))) (node (node (lf 118759605059732) (lf 1008892084880834588) (lf 7969786155846221561878) (lf 118759605059732)) (node (lf 4765294659) (lf 139646432919604) (lf 4765294659) (lf 4765294659)) (node (lf 6778560549) (lf 1117002666804592712) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 1103500666968145956) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 963864884028997672) (lf 828759099599880230) (lf 11476967587)) (node (lf 5436416009) (lf 1144050653250650164) (lf 5436416009) (lf 5436416009)) (node (lf 140203773452495) (lf 9150621008329054142554) (lf 140203773452495) (lf 140203773452495)) (node (lf 116557292929064) (lf 138002265882694) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 155659) (lf 94567328596012) (lf 630578719320277000) (lf 155659)) (node (lf 125355399856260) (lf 7113965608) (lf 972878685991010346) (lf 125355399856260)) (node (lf 927853687049044106) (lf 8265042165009354391606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 9372063014101892137072) (lf 2023669) (lf 2023669))) (node (node (lf 1155211) (lf 123154631229498) (lf 101164197216264) (lf 1155211)) (node (lf 4228243495) (lf 1144031961552699432) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 116555346772026) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 137998641659924) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 675621312663830548) (lf 12013723795)) (node (lf 3959775259) (lf 9150485875051465343020) (lf 3959775259) (lf 3959775259)) (node (lf 15101305051) (lf 9150593972437638709312) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 1130511268944838682) (lf 3309873) (lf 3309873))) (node (node (lf 981871590655615114) (lf 1080949679992553500) (lf 6272640667264605274138) (lf 981871590655615114)) (node (lf 125907571876035) (lf 1080973869248479284) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255434215590) (lf 8486466160781729382484) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473779) (lf 134701583482922) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204363) (lf 109960223064116) (lf 7453160220494521352200) (lf 1204363)) (node (lf 1035927981061849222) (lf 116553870164008) (lf 104465953325118) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 8265105215404137693238) (lf 120960038027404) (lf 120960038027404)) (node (lf 2040053) (lf 1130496974085505032) (lf 2040053) (lf 2040053))) (node (node (lf 7526974222789667537028) (lf 1116998270033264704) (lf 972852292208951304) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 1080990361923141672) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 1080983764853276730) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 137998641971220) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 774704900767809564) (lf 972858889278324756) (lf 1237015)) (node (lf 69823350956087) (lf 8412724198492798189612) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523571287) (lf 8412670170690432434248) (lf 8523571287) (lf 8523571287)) (node (lf 3162439) (lf 16845832224) (lf 3162439) (lf 3162439))) (node (node (lf 120956816408716) (lf 8043744272225569259548) (lf 91264163037216) (lf 120956816408716)) (node (lf 8412670172896167501956) (lf 1080981565829988404) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121000009) (lf 8486484176279750525014) (lf 8121000009) (lf 8121000009)) (node (lf 9060024331) (lf 138000521101360) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9463472261) (lf 136347495333899) (lf 74771488571400) (lf 9463472261)) (node (lf 58827831894059) (lf 1080969471201902632) (lf 972885277557702724) (lf 58827831894059)) (node (lf 62127843434569) (lf 1144014369366818870) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 1130534357481406472) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 1117009265149542484) (lf 5682272791614206427148) (lf 1695889)) (node (lf 3557072917) (lf 1035922479140732972) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 131948912394298) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 1130496975025029142) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 7895981168451274506268) (lf 765694402843901974) (lf 10134659209)) (node (lf 139650796011678) (lf 1144014369366392884) (lf 139650796011678) (lf 139650796011678)) (node (lf 1859683) (lf 9150593976835685220424) (lf 1859683) (lf 1859683)) (node (lf 3260753) (lf 134702523777060) (lf 3260753) (lf 3260753))) (node (node (lf 12819095703) (lf 8855473069064303984668) (lf 747687703466000420) (lf 12819095703)) (node (lf 44535120453641) (lf 1035953265466703924) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 1117010363385987158) (lf 62129856897071) (lf 62129856897071)) (node (lf 1116978478555529244) (lf 1130511271360757822) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1237127) (lf 1144014369970962486) (lf 7453232278088559411208) (lf 1237127)) (node (lf 97318390292645) (lf 1008918473160097832) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 981894675969933370) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 138001058463756) (lf 2056411) (lf 2056411))) (node (node (lf 5436088337) (lf 1035947767908483083) (lf 909804095509102604) (lf 5436088337)) (node (lf 105015642742935) (lf 1116987273641410604) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9371864829330008408128) (lf 14564368585) (lf 14564368585)) (node (lf 3309861) (lf 1130522263792844822) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 1080949679992504348) (lf 101165136740374) (lf 1269787)) (node (lf 13624713411) (lf 963875879145439284) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370084) (lf 9372062992111659581512) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277151) (lf 1130500274633703462) (lf 3277151) (lf 3277151))) (node (node (lf 12013854883) (lf 1035922479140667432) (lf 882806693175001126) (lf 12013854883)) (node (lf 118760746287240) (lf 963870381587251254) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788341966) (lf 9372026973210245202010) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 119856096297000) (lf 138003205521478) (lf 119856096297000) (lf 119856096297000))))) (node (node (node (node (lf 548883) (lf 1026915282369413164) (lf 5682263782215928414216) (lf 548883)) (node (lf 30239724216359) (lf 100059450884136) (lf 972870983906623530) (lf 30239724216359)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1130484879457419272) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 9060565050) (lf 7453340364479616499720) (lf 1155085)) (node (lf 35737416622121) (lf 119853881704488) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 981902372551442490) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 1130494775867523092) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 6125012668180596998164) (lf 7748434236364146507923)) (node (lf 483373) (lf 7896161321232462676012) (lf 483373) (lf 483373)) (node (lf 15101305045) (lf 1035933474525855808) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 1103500666297057306) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 7453232287984164061210) (lf 18143888236565)) (node (lf 125907840344261) (lf 1117004865827602484) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016421) (lf 8265123246295321624660) (lf 8121016421) (lf 8121016421)) (node (lf 3408249) (lf 1103500667370799146) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 117656804573236) (lf 6051225685288554807304) (lf 1597587)) (node (lf 22542605918217) (lf 125351036928040) (lf 107764488208452) (lf 22542605918217)) (node (lf 5436465223) (lf 8412697182392592056374) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 138001058430984) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 1035937874786959432) (lf 6051198665889813790732) (lf 253969)) (node (lf 105564995944592) (lf 139646433312808) (lf 105564995944592) (lf 105564995944592)) (node (lf 1108004270019068054) (lf 123152416636986) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 137998642053140) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044238822162438) (lf 864776894657396764) (lf 101165002522644) (lf 10256777044238822162438)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932064948254) (lf 8043744296414825070664) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3293511) (lf 16844898336) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 8265123215508996046876) (lf 107764488110112) (lf 2214846491)) (node (lf 56630687899719) (lf 1026940568519524404) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098281) (lf 9371927891819419615318) (lf 8121098281) (lf 8121098281)) (node (lf 85765396856843) (lf 138001461477438) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 10000375941) (lf 100064886734902) (lf 6272631650169745866760) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 954873077803057192) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192777) (lf 963875879145439290) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783927) (lf 1130485979237498892) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695879) (lf 1008923970718318603) (lf 6272586616372495335436) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1144008871808237612) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 1144050653250650170) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162395) (lf 138001058545686) (lf 3162395) (lf 3162395))) (node (node (lf 14563860617) (lf 9150359765465805717532) (lf 828753600967917590) (lf 14563860617)) (node (lf 35738356162593) (lf 117653516009524) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 8855464086054305038408) (lf 7181459491) (lf 7181459491)) (node (lf 3391829) (lf 1103489671851704356) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884652048) (lf 1144000075715657756) (lf 855785095276511268) (lf 10625756950164884652048)) (node (lf 48933703852101) (lf 1080990361923141684) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833871) (lf 8412724223781565628506) (lf 61030076833871) (lf 61030076833871)) (node (lf 94567328481320) (lf 1103500668712976446) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064122) (lf 6494019600652427411464) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1117004865827602472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 109958276907066) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 134699570216972) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 8781397853597086302220) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 8855392024062220468288) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 1103472078994309146) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 8412535038512355262492) (lf 7969849206241004863510) (lf 50031738740763)) (node (lf 15235375299) (lf 1035933474257109044) (lf 15235375299) (lf 15235375299)) (node (lf 6913024071) (lf 8265123241897275113548) (lf 6913024071) (lf 6913024071)) (node (lf 3457381) (lf 1130511269750145062) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 1144008871808172072) (lf 972878685722574886) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 1035927976698921014) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584210993) (lf 8855473106447699329120) (lf 7584210993) (lf 7584210993)) (node (lf 125353654517800) (lf 1103500669518282826) (lf 125353654517800) (lf 125353654517800))))) (node (node (node (node (lf 1138821) (lf 100064618266676) (lf 666607516339306504) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 96762392526896) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 918834386655871030) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1130488177992351752) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 136347495383051) (lf 7453367386077380771848) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 1035951066443415592) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 117654858416186) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1130500273425743892) (lf 3547567) (lf 3547567))) (node (node (lf 10182836931262867980292) (lf 1144040758518464614) (lf 693635711173345300) (lf 10182836931262867980292)) (node (lf 532509) (lf 8265105209906579554348) (lf 532509) (lf 532509)) (node (lf 14832803997) (lf 1116998268758081600) (lf 14832803997) (lf 14832803997)) (node (lf 3211583) (lf 137999715434528) (lf 3211583) (lf 3211583))) (node (node (lf 18143888187405) (lf 9371810766343270563868) (lf 84667764621338) (lf 18143888187405)) (node (lf 125908377247941) (lf 1080980466318344244) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584145481) (lf 8855446078252865290324) (lf 7584145481) (lf 7584145481)) (node (lf 3187075) (lf 138001058758704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 119856096297012) (lf 7010456377123196321800) (lf 872488965)) (node (lf 2751782921) (lf 136347495383080) (lf 118759604551760) (lf 2751782921)) (node (lf 647243) (lf 9371927874227233570870) (lf 647243) (lf 647243)) (node (lf 8523800679) (lf 1130511267736879112) (lf 8523800679) (lf 8523800679))) (node (node (lf 253959) (lf 1144024265575612488) (lf 828743704692031500) (lf 253959)) (node (lf 3691421747) (lf 94561892728876) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1035953265466703930) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 1130488178931875862) (lf 3293455) (lf 3293455))) (node (node (lf 12282159251) (lf 1026906483658653724) (lf 7969903248337021779988) (lf 12282159251)) (node (lf 106115691372703) (lf 1080958476085968940) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288929) (lf 9150548940839411433544) (lf 6510288929) (lf 6510288929)) (node (lf 3244363) (lf 16844980256) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 9150566931048665137180) (lf 972881979022753824) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1117012562409111604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 8855446079352376918102) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85771235573788) (lf 16845832262) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 13221666949) (lf 981884783385329718) (lf 738665110377365512) (lf 13221666949)) (node (lf 94569476931722) (lf 1026930672914726952) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901350691461298487312) (lf 1035933474257109050) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 1103472078054785036) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 1035945571368353878) (lf 693631313797922828) (lf 1140957193)) (node (lf 101717107957927) (lf 864785690750566444) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 8265042170506912530496) (lf 15101272279) (lf 15101272279)) (node (lf 3293467) (lf 1130511268676403222) (lf 3293467) (lf 3293467))) (node (node (lf 14564139157) (lf 900805692213329948) (lf 765694404723032086) (lf 14564139157)) (node (lf 12953567416) (lf 126450682773556) (lf 12953567416) (lf 12953567416)) (node (lf 15504007363) (lf 8855473093253559795784) (lf 15504007363) (lf 15504007363)) (node (lf 3178841) (lf 1103492970386636836) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 819749693805658152) (lf 90165322760228) (lf 2617548835)) (node (lf 48933166948361) (lf 136347495776308) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332299202606) (lf 9371954915616207143002) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 9060171816) (lf 134703328395332) (lf 9060171816) (lf 9060171816)))) (node (node (node (lf 13490004101) (lf 117656804573242) (lf 7453250292487068925960) (lf 13490004101)) (node (lf 96768634421388) (lf 1035944469373550632) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043744303020015894674) (lf 963882476215304250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204511772910) (lf 137998105182220) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1812111379) (lf 1035951068926492768) (lf 101164465651724) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 864785693569187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 8265105220901695832128) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 1103475377529241626) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 900805692213379100) (lf 972859988790345750) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 1144019866924613684) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 9150611993433217990732) (lf 6912794663) (lf 6912794663)) (node (lf 3162479) (lf 137999850012710) (lf 3162479) (lf 3162479))) (node (node (lf 55528894308389) (lf 109955995041832) (lf 8781505954281794551846) (lf 55528894308389)) (node (lf 58829979639883) (lf 7527136373262611120182) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974510) (lf 9150621013826612281444) (lf 1974510) (lf 1974510)) (node (lf 9329000488) (lf 138003205521488) (lf 9329000488) (lf 9329000488)))))) (node (node (node (node (node (lf 286725) (lf 139647305891880) (lf 5682227753418909384712) (lf 286725)) (node (lf 125905692565637) (lf 123151745187880) (lf 1071947978161913894) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 8486367065097252634678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 9372063008604333998182) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 119856096297018) (lf 882806691161735176) (lf 221195)) (node (lf 3154468903) (lf 1026938369496236072) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 1144026463994478650) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 1130485979774369812) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1035953267949748324) (lf 909804095912099852) (lf 12013707411)) (node (lf 136352328261814) (lf 8412616112101741101100) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126020867820175514) (lf 981890278997311552) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3211569) (lf 1103486372645683226) (lf 3211569) (lf 3211569))) (node (node (lf 120407194820755) (lf 1026906483658801180) (lf 855768595756744730) (lf 120407194820755)) (node (lf 97926681115941660810297348) (lf 1008916274136809524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135255904018658) (lf 8043744303011894837332) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359091) (lf 138001058709546) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 105562176487476) (lf 7010438362724686807048) (lf 1204359)) (node (lf 127005875298467) (lf 105557411708968) (lf 882809992917844030) (lf 127005875298467)) (node (lf 121509793800333) (lf 9150539923744552026166) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 1103473177297993736) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 981890281211904064) (lf 972852292208869384) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 1117018059967332392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 47834326425623) (lf 1026940568519524410) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 1103489670777962516) (lf 3293449) (lf 3293449))) (node (node (lf 14295474325) (lf 1144046256076603504) (lf 101165002129428) (lf 14295474325)) (node (lf 35738356244535) (lf 8855419034664868462636) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510272591) (lf 9150503904843137646664) (lf 6510272591) (lf 6510272591)) (node (lf 3547567) (lf 134701985955872) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 8486421093999130017820) (lf 101166075904032) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 1026938369496236084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121098341) (lf 9371981933915436531796) (lf 8121098341) (lf 8121098341)) (node (lf 3408255) (lf 1103492971191943216) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 9329000500) (lf 738665108095631368) (lf 2483134469)) (node (lf 1400875) (lf 1026926274868150312) (lf 7969903271426765963326) (lf 1400875)) (node (lf 16040714443) (lf 9371972910223507357750) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 137997836746760) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 666609716033650700) (lf 1187979)) (node (lf 12282388643) (lf 981879282806980652) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 1080990361923141690) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326229) (lf 1103473178237517846) (lf 3326229) (lf 3326229))) (node (node (lf 100615985488019) (lf 774704901707366428) (lf 693636810684973078) (lf 100615985488019)) (node (lf 139650863194294) (lf 1026920777309929524) (lf 139650863194294) (lf 139650863194294)) (node (lf 1843420) (lf 9150566955237920948296) (lf 1843420) (lf 1843420)) (node (lf 3178833) (lf 1130496975964553252) (lf 3178833) (lf 3178833))) (node (node (lf 516127) (lf 8486529180390187106332) (lf 6494001601647080685604) (lf 516127)) (node (lf 40136939708425) (lf 1080987063388209204) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 9371972927815693402198) (lf 62129856929871) (lf 62129856929871)) (node (lf 981870490002604060) (lf 134704671424600) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 319495) (lf 1080963975456096310) (lf 7010510420318724866056) (lf 319495)) (node (lf 26941055131661) (lf 1144024264971190312) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 918844280247222330) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 1103478675124649996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 1008926172358901850) (lf 101164465258508) (lf 3288473609)) (node (lf 105015642841255) (lf 1026915279751823404) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 9150485886046581620800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 134700241387542) (lf 3277089) (lf 3277089))) (node (node (lf 972878684649324680) (lf 1026906483658752028) (lf 882806692101259286) (lf 972878684649324680)) (node (lf 5033730115) (lf 900825483422728244) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1144024264971468872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 1130522264732368932) (lf 3473755) (lf 3473755))) (node (node (lf 12013838499) (lf 981879282806915112) (lf 792724798580326438) (lf 12013838499)) (node (lf 5973286921) (lf 864791188308705334) (lf 5973286921) (lf 5973286921)) (node (lf 139654084813030) (lf 9371981937213971415130) (lf 139654084813030) (lf 139654084813030)) (node (lf 117656804573224) (lf 16442327110) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 286731) (lf 981879282806915079) (lf 7453115184498247565320) (lf 286731)) (node (lf 125355869642884) (lf 131948911951912) (lf 93463857643562) (lf 125355869642884)) (node (lf 981897982156300426) (lf 8412616117599299239990) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 1103458883646619656) (lf 2056437) (lf 2056437))) (node (node (lf 1269899) (lf 125353654517818) (lf 972878683709308936) (lf 1269899)) (node (lf 7449468967) (lf 1008926169741606952) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1080980466318344250) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 1103472078591655956) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 1144039659006836836) (lf 7453160227091591118868) (lf 14161207443)) (node (lf 34638576050203) (lf 8486421102795223040044) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 9371954901322555981888) (lf 14832853205) (lf 14832853205)) (node (lf 3326257) (lf 137999044624410) (lf 3326257) (lf 3326257))) (node (node (lf 981870491076804746) (lf 1116978477548388380) (lf 828753601236353050) (lf 981870491076804746)) (node (lf 125907840311491) (lf 1117002666804314164) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255904018598) (lf 8855401042256591503444) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506547) (lf 138000118366250) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335435) (lf 112159514787892) (lf 675614716265152520) (lf 1335435)) (node (lf 126456052375686) (lf 117653516009512) (lf 972881985465417790) (lf 126456052375686)) (node (lf 120960037978252) (lf 8855401025763917086774) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007269) (lf 1103478674856214536) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 1144019866924613643) (lf 5534689831825006821388) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 1117019159478976552) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 1117012562409111610) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 1103492969312894996) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 85765396955164) (lf 828753600833699860) (lf 47832447049751)) (node (lf 69823216705591) (lf 9150593961442522431532) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523538511) (lf 8486457146985404858440) (lf 8523538511) (lf 8523538511)) (node (lf 3211591) (lf 134702925594656) (lf 3211591) (lf 3211591))) (node (node (lf 990878240020267148) (lf 8265105201110486532124) (lf 972870983906312224) (lf 990878240020267148)) (node (lf 43435608825923) (lf 1117010363385823284) (lf 43435608825923) (lf 43435608825923)) (node (lf 8120999977) (lf 981902373625217110) (lf 8120999977) (lf 8120999977)) (node (lf 123154362793995) (lf 1103500667773452336) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 10000343173) (lf 136348770959412) (lf 909801896485847048) (lf 10000343173)) (node (lf 58827831861283) (lf 1116998268757737512) (lf 1071967769371164742) (lf 58827831861283)) (node (lf 53331750395977) (lf 900825483422728250) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 1103463281961631756) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 981902375571374166) (lf 675616915288408076) (lf 1302667)) (node (lf 1387137825643986964) (lf 94565113954348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 139646433312826) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 1103478675795738646) (lf 3277079) (lf 3277079))) (node (node (lf 12416376981) (lf 8043555121041219354652) (lf 792716001010778134) (lf 12416376981)) (node (lf 1581121) (lf 105557411708980) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9371954905720602493000) (lf 6913040483) (lf 6913040483)) (node (lf 3293521) (lf 138001058660388) (lf 3293521) (lf 3293521))) (node (node (lf 104464276209814) (lf 9150620974244193681436) (lf 6494019616045590200356) (lf 104464276209814)) (node (lf 5973286983) (lf 1080989262411497524) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574799) (lf 9150666042126304673878) (lf 69826572574799) (lf 69826572574799)) (node (lf 94560953106439) (lf 138001460543550) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1368199) (lf 105562176487482) (lf 747672310303211528) (lf 1368199)) (node (lf 97318390292621) (lf 1026932871938015272) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1008916274136809530) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1130507969470382092) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 1035947770391609434) (lf 972854491231813644) (lf 5436219409)) (node (lf 135802505322647) (lf 1144008871808286764) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 7896161332227578953792) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 1130534358420930582) (lf 3162407) (lf 3162407))) (node (node (lf 32437539397651) (lf 1116978477548339228) (lf 855766397270605846) (lf 32437539397651)) (node (lf 14161584323) (lf 981890277923356724) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 8043744298613848326220) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 134702523793446) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 94565113888808) (lf 101166210400294) (lf 15235080355)) (node (lf 13490487432) (lf 981884780365168694) (lf 13490487432) (lf 13490487432)) (node (lf 139654017630414) (lf 9372063002007264231514) (lf 139654017630414) (lf 139654017630414)) (node (lf 123154362794024) (lf 138004682096710) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 666607513789169672) (lf 548899)) (node (lf 56628540153895) (lf 864791188308672552) (lf 101166881570864) (lf 56628540153895)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 1103464381204840456) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 9329000506) (lf 855758701360300040) (lf 42334217805837)) (node (lf 62126769446959) (lf 1080983764853276712) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 1008923970718318650) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 1103475377126588436) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1117019160754192486) (lf 6272586620770541846548) (lf 1220629)) (node (lf 483357) (lf 8265096202707324796972) (lf 483357) (lf 483357)) (node (lf 15101305037) (lf 8855473088855513284672) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 1130522264061280282) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 8043645193033766928412) (lf 792718202181648410) (lf 18143888236557)) (node (lf 125908377215173) (lf 963886874261880884) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040457) (lf 9150566961834990714964) (lf 6913040457) (lf 6913040457)) (node (lf 3449251) (lf 1130522265135022122) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 117653515960331) (lf 6125012661583527231496) (lf 1597603)) (node (lf 2751782949) (lf 126450682773544) (lf 111063023042630) (lf 2751782949)) (node (lf 663631) (lf 8486484158687564480566) (lf 663631) (lf 663631)) (node (lf 8121147495) (lf 1103486371437723656) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 1080973871060746312) (lf 6124985642184786214924) (lf 647185)) (node (lf 131954281685164) (lf 1117024657037197352) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108004270019068054) (lf 1080987063388209210) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211535) (lf 1103500665894404116) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965446) (lf 900805692213231644) (lf 882786895523250196) (lf 10256777044239291965446)) (node (lf 96114251527134608856825886) (lf 9371972904725949218860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288354633530064926) (lf 8265105225299742343240) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3342663) (lf 134703730999328) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 8486484144393913319452) (lf 12348604448) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1035947767908483124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7583899689) (lf 8412724221582542372950) (lf 7583899689) (lf 7583899689)) (node (lf 85771235524636) (lf 134703329247300) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 6493992579054663139336) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 963880277192015912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487368) (lf 981890277923356730) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577781975) (lf 1130488178260787212) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 1008923973604081750) (lf 828747003226963980) (lf 1695903)) (node (lf 11437512784544503578646) (lf 8043600165833586163756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441764553) (lf 7527172407557188288576) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195163) (lf 1103486372377247766) (lf 3195163) (lf 3195163))) (node (node (lf 14564139159) (lf 9371720694350722990108) (lf 7010510428015306260502) (lf 14564139159)) (node (lf 4362477601) (lf 119852807700532) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 9150611991234194735176) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 1130511269615927332) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919820304) (lf 9150666010240467468316) (lf 882806693040783396) (lf 87046201075363972919820304)) (node (lf 5436416069) (lf 1117019159478976564) (lf 5436416069) (lf 5436416069)) (node (lf 69826438324303) (lf 8486511200076538052698) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060122664) (lf 1130522266477199422) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 79791760605864921497911300) (lf 109960491499578) (lf 828755799051681800) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 963886874261880872) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134419) (lf 1080973869248479290) (lf 14430134419) (lf 14430134419)) (node (lf 8523735103) (lf 137998105100300) (lf 8523735103) (lf 8523735103))) (node (node (lf 96766755176584) (lf 1144034161180262490) (lf 828759097855049740) (lf 96766755176584)) (node (lf 9076653869361651925142) (lf 8043645201829859950636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 9150539929242110165056) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 1130493676758532122) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 9150404801462079504412) (lf 82468741365782) (lf 50031738707987)) (node (lf 1017928978064244931) (lf 105560230330420) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7986864231) (lf 9371927886321861476428) (lf 7986864231) (lf 7986864231)) (node (lf 3506533) (lf 134701315047462) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 100059182432296) (lf 1071957877524906022) (lf 1351717)) (node (lf 1663051) (lf 100062672142390) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 9150666047623862812768) (lf 62129856716849) (lf 62129856716849)) (node (lf 126452897726504) (lf 1130522267282505802) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 1204357) (lf 100064886702132) (lf 666607517010395144) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 981884780365135912) (lf 972874282441424944) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 8855355989767643299894) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056419) (lf 134699301470216) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 136348770959418) (lf 882780299124572168) (lf 81000834017453136398098442)) (node (lf 35737416572945) (lf 1080987063388209192) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973401671) (lf 1080981565829988410) (lf 5973401671) (lf 5973401671)) (node (lf 3178761) (lf 134702523645972) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046450943836164) (lf 131950724382826) (lf 7969687075554907602964) (lf 10182981046450943836164)) (node (lf 434221) (lf 8412679162496524402732) (lf 434221) (lf 434221)) (node (lf 14832738461) (lf 1144019866924957760) (lf 14832738461) (lf 14832738461)) (node (lf 3244351) (lf 134701314785312) (lf 3244351) (lf 3244351))) (node (node (lf 2214830101) (lf 8265042150715703230492) (lf 909811792493494298) (lf 2214830101)) (node (lf 125907840311429) (lf 1117009263874179124) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584145449) (lf 9150593983432754987092) (lf 7584145449) (lf 7584145449)) (node (lf 3219847) (lf 1130507971886301232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 123154362794036) (lf 7231817306008113594376) (lf 1409359877)) (node (lf 26940786647049) (lf 139646432919592) (lf 104458973921342) (lf 26940786647049)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 134699301781512) (lf 8523800663) (lf 8523800663))) (node (node (lf 385055) (lf 981896878281670732) (lf 7010429357724455305228) (lf 385055)) (node (lf 3959857203) (lf 864785690750517292) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1080989262411497530) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 134700240994326) (lf 3326223) (lf 3326223))) (node (node (lf 14429642899) (lf 1035913683047612444) (lf 972858889278717972) (lf 14429642899)) (node (lf 140200686117047) (lf 1116987273641803820) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510223393) (lf 9371909869724328706120) (lf 6510223393) (lf 6510223393)) (node (lf 3260747) (lf 134704670638112) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 9371927859933582409756) (lf 5369282592) (lf 4228112411)) (node (lf 1646665) (lf 1144034160575987764) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 9150593984532266614870) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 864776899690758172) (lf 134703731900490) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 13221798021) (lf 981884783653765174) (lf 738665111048454152) (lf 13221798021)) (node (lf 11476942986) (lf 1035937872303685672) (lf 11476942986) (lf 11476942986)) (node (lf 101553901350691461298454544) (lf 105560230330426) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161176) (lf 1130493675819008012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731789) (lf 1117010364392734806) (lf 7969687071156861091852) (lf 2214731789)) (node (lf 105015777091751) (lf 900814488306401324) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043081) (lf 8412616123096857378880) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326235) (lf 134700241305622) (lf 3326235) (lf 3326235))) (node (node (lf 14564139145) (lf 954848888547082268) (lf 7453250300183650320406) (lf 14564139145)) (node (lf 12953567408) (lf 7114014772) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 9150620998433449492552) (lf 15504007331) (lf 15504007331)) (node (lf 3227993) (lf 1130514568150859812) (lf 3227993) (lf 3227993))) (node (node (lf 2885984291) (lf 94561892663336) (lf 828755801064947750) (lf 2885984291)) (node (lf 4899512329) (lf 139646433312820) (lf 4899512329) (lf 4899512329)) (node (lf 140203907735783) (lf 8486529214475047567450) (lf 140203907735783) (lf 140203907735783)) (node (lf 9328607272) (lf 138001863278660) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 13490069641) (lf 117653516009483) (lf 828759097586614280) (lf 13490069641)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 981896874993221690) (lf 1744981) (lf 1744981)) (node (lf 1148555360443678910) (lf 1103500665357533196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 972878683977744396) (lf 1812127763)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 8412679173491640680512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 1130496975293464602) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 954848888547131420) (lf 738675003700281370) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 918844280247222324) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 8855473095452583051340) (lf 56631493189671) (lf 56631493189671)) (node (lf 3285391) (lf 1103500667102363686) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 112155286732840) (lf 909818389160575014) (lf 55528894341157)) (node (lf 58829979607107) (lf 7896071254737473241142) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175186096) (lf 9371981942711529554020) (lf 16175186096) (lf 16175186096)) (node (lf 131950724382760) (lf 138004682096720) (lf 131950724382760) (lf 131950724382760)))))))
set_option maxRecDepth 524288 in
private def p39406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c33580c5258e1ae41a7868f068e1bcc168821ca56b4b3412782610cd609c41398f991f66022413f9301036607340e58eef1e323d0c59f806501d6031435c868f0de64ad47c0930f258e2544988c34f05a20d1a987c0eb047239347e5930f25c11f3e3e786eea61f05647a181951d714ad603781e3256a08a2986c1bd02614c2e151928504394c263ce86eea6034b3412782730cd60d341a492f585fe0d82966d2cd019e4c22966ce831e86037c042866f26023e6497a930901a607340e58eef1e3206b40cb80ff00ca2cfc966866b25c203141438f8104520b4409886c90d961a1c34586e10dae07540bd81790a4a09344ea5309849e4bfc3359308a5eb093c97f866b25ea4c269688348a5eb3a0c1278f4300664b6c78c819726023e6413d81e31f020a1c033803701be4b34042866d01ae07342098eef1ff22cfc07f84fd25e94c1e3cf86d6a6033a0c12792ff1e86037c966808504c219b4335826d04be3da40198037008e4b6c78c819701321aac34386d526020d2406b81cd08263bbc7fc930581fe4c0e27e817aa603093c96892ff84f209f497ec09103ca097a97dc41508463fbc7f18fff06ca0f0497b52f98f3a1cb297bc43500d2070406286b50d721a1c34787470e62116429183b6a5eb05ec06292f38dae4bc63cf86b6801705ec36b86db0d161a4c35b873f018a002c200424f849e3f2a977c6db0efe1cfa976c6e103a94b8607f806525c14bae335834901b20d3c21892e983a60314973d2c30dc14b9633692df811e063295dd2bb032e02347414b3d8c46185c036806f05f22cf2127c66b049e3ecc1ac92dd86924b5e06582b4849f2c9c7cc824f04c63da41338e8300ae023413f866d1e864b3496e8e4d25be064c05580cb1622063416882e105be3c647778f8101fe078496b52df80c603ac966827f01124b7c0e681cb1dde3c6459f92e381fe0314970c6b50d6e1ae4343868b0d1e1b8436b86cd03aa05ec2918132a5bf09fc044866b069a0d2416f834f25b23e0296ec057011a19bc0788209015600cc0ac81ab25b7072c95c52d9847203ac966806703a61b8437286e70d0e1a3c34986b50d461c2c062807b055211347ff52d780ce08e4098821d0d9e4b563bf86f4a5a704c403987d38d921f3e3ce869e8d871b8c2b5c79f0d85093e3e98fcb06b23ecc3e7824f0ad619ac1058f6904663e04959c2df06991f4e3e987cfa5a61f3c95952d38cda188430b81cd1dde3fbc25d84a916354ace33586210c2e073477792b31fdd4b461ac8fcaa56712ec2548b20964f024412d47d38cd60d223e8c6950ded1f3e33786210c2e073429685250976151c58e424f8cda19ac310861713ea279c59389ef13be1f5412d8f99049a093c3e787d10fa619b44f3820f0cde07349648f1902e624b47a181ad03564acc968814f06c14b460e6866b01e60d3406c82d105da10c47c08fff043a03b4967c6f7018a1a5435e52b38cd64acc1a352c98cda4b22107d2cd1e85082e1058021041d4b360d9866d036a06dc78c8eef2597023c96440bd817e02f44a8c1e1043915ae2b58b3d12a14b260858190a58f0a8c962c0c50e0a4b0e3ce86b4a57b03b47ff52bb832606540cb8eb91d06400602a80aa967f11047f74b3d8cd6034c1a649518ad619ac1a3834d039a072c4a88e4d16523f2c1ac8fb3047208fc7c08b398f063da2594c66d0cd6188430b89f513ce2c9e296852513ca27a4591c4dd096925467e58f431e3219bc0af81592002151475c81ab0a7a06544a84b118cd62c3e065834c961701bc3c1c1e3045115ae2b586170c1e0c0c33246998d321e0a40bc361069115ae30f860f0ad62ca459f88170bfa2c2a40bc60f0c3e15ac30b859b0b0e205a585c66d1616206459e8b27072a0e3495d8b10902f19b4584881716722c8c1ca838d25762c3a59fc5b30b7217f44f84b298c3e183c2b5861716522c344f985a516764ad42c44b29903619b45948b3f072a0e3495e52c180464afe01b8208a57b2c4c95dc41107f63fe295cc66d256f023c0c852b585be3f2a959c2e11f954ac633585ef01ae0d22957c5df0cfd1c6e32d82ff028a0b1c17b469d8c620e4c28d849283df1a7438d41ed83da07bc31540a38a3e028a956c62d09d6198a955c48325531d6432f869b8d361e62953c14505f14a9631a865ea54749e401c47178f4a1c5a950c12703554a7e318846b09b614740938494a53b119c241529b8a2219ca94cc64d09c64a5a3c5c78b0c151d963a987a50ec94a5e31686628eb71e943ad529586be4a4e15980d88147028c0d652918c5e15aa947c4c1251b1194240528b803e00d41d25289998e168c51d50ada51242b41e590a6a5130f841e790a4a50f0a94942c6ef0f3a1c12941c66b0ce500060048005000210d41e484a3076e4a06099927f8e6649f63bf86cea4f7034406a8038a4f3079c0f4862aa4ef145c216527588661172939c035025549c628b842e8cd313c4334526f8c5a19a2936c66b199d49ae03580f5010149a622c92678e5a49963ce87468973185c25a8c9c896712e430d84b2a4c719bc2a5526189fa390a92fc6210c26497628f867284b307ac12c525b8a2e19ca92cc3fb09fd495e33c8dbd8f261e8e3d287a29b3b189430d82290b19363e6c78d9d098636f26c7c4c7099a363a238c63b0cbd11be23784710071495622884551af5) (ReplayFast.packedGroup 6 0x19ac0e682e106994ebe11f8f44a757041496d4b29a75619bc9d381cb039a4ebc0d581251652056412082451c5238949d9c1e304114ebe9d7894527630c4c4a353af81ae032c06793af02b240049d993b5032e4ec471053b5a76238729d9ce112763091459450018196033c80053af8cde19b49d680ab0162008c02c841308514eb69d693af1ca2065472b53af833a065c74453ad9d1a3bcc0cd8e5aa74f19ac9d353ab8cd64e9c11d81cd16514ea633585e70bde17c4218894ea74f0d3417f8348a74b3ce40db8ee4a60306cc79281b5036e3bfc2028ecca59b04c407f80fb1d112ad63ce86fa8d1f110c21c8fe88d0f019c14280c50d721a3c37986b50d0e1c1433581e1269a2544980857305a24b341a38ab5069e172415453a38122096c12f826103b64c029d0c1e10b0208929cfd33712a14e763c886f2a73704c47665399846608e471253978dca4e363c886a2a70f019c11c9386a68b093c142800b0cd64e449cb9345271a073420282e11df60d1c790834f036a054c0a78e291d2a018c0ca92e8a71b002c9a293971d924e340db8f20a68b020c04380891df63dac0e59344a72f03ac790538d80163b24032824f27220a1406286b90d1e1b349c68065026612a47bc53958326074a9c9c68f26654e4621c8f7ca71f0194062933902714e3607c80ff25b63bea9c5c0d7069934563358d15267e172468f5389836e06f47795387807e01ca9c2cf7b0b023f929c1c79f0d594b1696282a4a7030b444a8537f9df64df62c08f0ea6f717242e18deaa6f3015c0555363a6c64da29bbc08900ce07849a682530de31bc49bac79f0df94cde99b86f2a6e7019c9a653718b8a379a943cf7b1c864d340739286a6df06d40cb80c501364db635a879d0d554dae02c80aea6d3023402680aaa6cf19ac66585c519894d963368de3198e05cc4e653638cde4d860a681aaa6bf10fc2218fe48d2f1cdc06286970d7d1a5637786f70d0e1a5434f8735265d4d76347935b8d7203129acd329050a19b49958eff1f1e3e4c71684430bee378c663817526af031435a86b90d0e1a3c34f8731265f4cbc03b5355818a0ee435c93538f221cc29a8c06700d23de29a7c1db04bd4d360f0821ea69719ac311861705f20d841a3534986d212a41de53478b020ee29a2d2b9267b00cc12f533580ce08744a881db04be3e0a964c4431f491a2e2dd836909fa101a202c08f2591002e00592ff164e093c202868b1f0d4cce366813093df03e407f92db1dfd1a2e127800b080a19ac044868b06c20d1c1a482d105da06cc0e589eea5c72acc1258a3aa56b01cc0028130929f4ccc062468b849e002c7ce8405a5fe2c9c037866f0cda19ac16f834d0452033c06b81b3039600dc0ed81e3035a104c202868b1e523c047348f4b1f063ea40cb84fd04d2253a345c06526564ad4971868b04c6099c72f52e3850a3ce473c8f1101d6065c22292e2a56b19bc0d6866d1cca3d1c77f8f251f2209ac0cb84fd129d10160e680cf164e4ad4766400b80de002c0f18405049e19ac99a81b3039a072c1b0834705a24cf29a1d33901891a4e34980c4a6831e44366533f8cd6348468d85d31a2d4cf6046931b265627bc7ce533b89523b52525c66b149629442e28a4c93df0a1476a8f2d1e0a019407f80eb026227bc99cc6cd266f1e4435c46938d261aea99ac66b102d4cce35e82a70e1b1a5438653318382071475e532f80120ee2996c0691dc14cae04380891dfd4ca607780e71c8d4c9e02b8208a64b1e74364400b801601bc991c61f0c2e4c862c3822aa5c70194971531980ca010407292ef80e60314961d2c30d3d2c96254813893df3b5403284450189203e037840585be08a2005c08d263609dc127866f0cda0084019803725b6203c99080cb01ae06cc05780ab082606ac20a8193001607344f7400b80664b6c0ed931b04ee0224145931900ca002c5928f011f5203fc22284fd0b761014977817a8db71dfc36d4b25847e098c3458fc102b2390a345c28b011219b421f85bb164a094c37e868b0d6e031407584fd1de5002e7a58ef71e3a3d7c07f80eb00154c863358349069a0b7c1b05319a63609dc33592b5069a0b7c1768ed4a56b00cc96d80370cda035c0e684131da23b1475e8ee504c616ec27e8b2493df4ad4766480f811a4c6c13b824f101e0b7c11389ef26324b347c3531f8cd6032c40b53198cd62aac55a85c90bfe2aca7abcf571c4a0f1c7ad52cd8cd6092c51f85d3146d27be33589ef13ea174c4f6480f80664b6c01b8021011a4c6c13b866d0cd60d1c588834d069e02bc05580d70366073420a819308264b347688ecd1d823b1475e8ee5050a0224075844509fa098c40792c6a59b09dc03292b5259a0a2c0448fa91ebe3ce413180eb088a4b1a966c5bb13de0c5451c52b59e4a3e0c77f8f9101d60a1404380ff0017111427e800a849f093c966808d256a083c98c931d84ee4c6e0f5825ea633083c9688fcaa62f0d3c0e9531583fa36da968c66b06b20b7c1a3420fa56a3da47c08237041e4b42987c2d1069e4c2a968cf81261e3ecc95e824f259a09bc7cc82870112019c3358b3f018a1ae434786f312a20b4496852bda57a3d0a968d2d1068d4c4e37a86938d261b3c098530fa56a3da47c081dd259a02341278261052609dc12f803325b63c640438b3f260203ac7a153018502)) (q (ReplayFast.packedGroup 6 0x3b34154824b0be24c746325445880a4c5c72a803d2876072c76c828d1d8203940d980632882031435b879f0d121ad43ce86e10d3e1aac0b693e70196033c336807304260fe40c7819303a60264a21c34f04c20ad21fcc4051d82035c067866d006a03e4082841300323a1c77283f9033a026a98bc4052876072c76c828d1d8203940d980632882031435a879d0dc21a7c9dc8e87007e01cc11a8ec5262e4de2a20c089010a3b34a108e54a877110477040bb8396033c031866d05a64eec79880e500e61a7c350879d0f3e1ad436486ad287602ec14082871f3e3e249df942104be09847378033013250fe0c9818ea877072c0d9806328763a9407d813309523f3aa1ec43d018950ee0e58f3101ca06cc03193b91cde0214a1cc0c5286f10dc2208fe8a7bb3e7c1698ed0a62f064c20281b31d8a3b0498b93dca86b06cc065827b1e3a4c5c15a5433850e0784044866b0d761bd406282250ae617542f78b3ea86319ac9de542f81fe06f4044830f05a605e49fe942da6821b62978c019018a4bc4344542b8ede1c0a7a5cf4b25fa3e0aa14c2e127b15096a128f18a8130794a04542788263d7aa12c30f1f31508e2098fa88e571e4439547378e4a1cdaa10c08d04de096a391c7230ede1b72a0fc31312f94db69b680c4a83b015c138941b83ca0822a0cc79f282f1adc06252f3861e03149798178a4cb031422f92650d6950560728f20a82703f407d8efb080a3b22966c66d259a04c404780f9031d50460d992e52661503e7c1830f1f3d5036048931aa817064c0cb93791cd95026048826d04b9501e9cb81d2a80b078c4074cbf862632faa01c61f0c2e1632a00c06301ba5002748c03d007e3a4472893791d39500604c807527ff4e3435753fd81fe04c29fdc30f04a14fe65c8831318f54fde33593f583960d229f9c46709014fc6044825099c70c4467153ef8bc217f20c6c08f0cde19b415a80cb01e606349f6d2b9020a06c2591c08f0cde19b400f805b00ae2c8a9f3c6fb097201c49f393e505fe4fa69f48b5ea7d70c545af53e986222dda9f3c4b90df601c49f282ff06260c6462f53e5880a188c30b816127560bda9e6c06301ca06dc0e9813113374d0437246fb93363a2437d93e51c391bee9e686fb048a3c029f2c1591e091bee4cd8e890df6056c0a68f171de63af46ddc66f0c2e18846dd46fb8df638729f0c7510e4a1aca37dc6fb13363a240ae8f048df73c5c1f386faa78b00f40208e5727133bdc679c0f304e60ad237dc06313363a2425c82d1279a090c11e8f051dee3bec02d81e305c60b7c1048ebd1e120984139826d27123bcc72b8eff2656039401e828900ea1a7c3ce86c90df604c4009825293373c1425c8ef3133606e499882e11e11266e6798f010cde045c0d58f0509720bfc4c593ad26f23bdc079808d05a24f8478493c505c63af498d82b500ca4b3477f932b04c21b3c14481df0efe266a9e2c4b91e0a0bfc9e68efb278a08d49f1c1531c394f866798f010cde045c0d58f0509720bfc4c593ad26f23bdc07982d105be0b8477d8ebd056a019c0ee92cd04c209bc3678eff26561dfc143899b8e02094a4c5c99b0622262a679c66f022e06ac67993d792d63476189898a99e73bcc337811709723c1417f93cd0c1e188468e849519e60d5478482df04763bea679ccf316ed347608b93ad1de603ac25c8f0506060bfc16893cd02ae057c75e93311c3a0194966803f047e08e43648ef71df61e7402b82df03c61a7c3828f09041201d4141835504c20a9c2d98d1c99e704646795379811a03cc1399378a63b101433580d70bd64b0e33b8eeea4db0f3465ac0c5258601d25a4c01f009a2c8e0d8818e89732c8c5a48b23097219ac19793d6991b05641ae4b298cde151a591c66d195649b433785250a8e32d244ac30506b91a6e34d875889732c8c44a93d3025a19b4655926d0c4212e244acb2316be225444b93cd0cd62ca49de866d195649b4337860f0c423a240d5898b0232323424a84e90a4a32d2594d3ab1e0a4f6478093e11dee07e41198b29263a3bea9f0d3ab27b23c043c18efb0472056470e53dd8cde032c9ee82b4a7b319ac1ac8346897314b42928c9d0972137465a4b4986262d22591c66b27c20d349f093d9039a19b430b862116454f869ec866d0c2e18849e9812d16470c4c5dc852d0a4a2eac5918bc4a7bf023c3368191031a19bc019801f020a4f741044dbb8a7a128425a85451b754f7613981b0a7b74d147b653d98cd64f5e1898bdea7ab1af406253d39e12101476c53d1880a3c123aac7a10ea94f3e26e8544a79b28e41898a0ca797104c7e853c984be3e22604cc0918bd4f1e0338951043a4d3c77f53c59df63c2431186171d7a0bf41698c0917ed31361ac8f04981319ac6048327065e347a604c66b189a0ca460453c38be2179a9e0cfd1087e3f629dfc08f04b54ef60e5834c880b072420253b9811e19b49dc53bb811e19b401e803f1cde3a949dcc105034a063a40bceff0b763c4214fcb29052619ac14f881695ef498470e4af58cd6279630185ea853f2ca459382930cda185c33586210366072c0e6932b06c20d1c25d82d115ea3ef414f89f513ce14b44f2429f88820a5414f8ed51e0a12a407f938e95eb19b43358b0115ee14b457a4b2584fe0a047b549ef80ca3e3c4f781c516494ede2208f78a76b) (q (ReplayFast.packedGroup 6 0x512ca10877f1cc61ac404c48d5a69e50540e993cd0dce504c3bf8e950d624ee404c8e6284930fe4202940d0d5a50dc12446ad8cde185c31080891e4a3e3c25484bb0a8e3e4c29f88d48493503411883f9039610140d9806304923e2479280e5286a031435c86ad0f2200149995435a81a3c9433786170cd618842a38f9309763e3c29f84a91b820cc464b46ad87f2503479280e503963e2411881b30196033c031866d0d6a1ae43ce87910d561b843668131287e03e41a78355031e3e0c0c982b5286a098404c4249a88208c41fc81cb0366018c1248005277604c414493428493510411883f9039606cc06b80d3019e018c3368249031e00cc01a80f9082604c4367877f0d761ccc062828904563f442b993491f9d0926038824928a2072c124945d032608c41fc816d27ce06cc03180c50d6a1ae435d94350f3a1e443bf86ad0dc21b343908267049604dc7948f9f03aa14a419d545d851209fc7cf424983260fe40b693e7039610140d980630cde185c3108249288250d40628289049a3cc42a38fd309763f3ca2dc53f0952325aa1ac23107f206cc031866d0cd61ad435c86bb0f3a1e443bf86e10d9a04c409b80fb286a512ca1f81d50a520c4465854359cb64ee47464249832650340b693e70366018c04a80dd0d5a09841248269018a1ad43ce86e1286a078c59182088d5b037411883f9039606cc03180990d5e1ab43c8879f0d9a1adc09b80c509520cae1448fce846302ec0e581b301ae033c031866d046250547b98f21276e4d3ca2a8f6b277e097c1308033006e07940c784131e8a064c7bd808b06561e7c35680991cc650847b68355050608fc963432b8d6e1b8c062832b03a5515605d934f276e072c7b994150366018c0448289018a1ad43ce869f00ea0f947be534f807a00fc73193b91d2908c6a1b81cb00c608c4396879d0d3e4d3c020945528b63cc2a2ad34f008208c4396879d0d3e503403194551e4a516e0729459848601caa2bc2911f31515611887310f221ae40d9806301120a24a29c0c5288303940748f3ca69f08c439887910d720b440e581b300c6287c9978f531e3a022414480e501894c5e1aa82a884630b441fc80d304624c5c3c180d7019e018c038866d1ebe104c7ad836306da12a47ab83b6a65f503450f8f46a62f08c4a0682d107f2072c0d980d701a6033c3368229006e104c79c8fd11f22022414493168463503416883f902da4f9c0e581b3011608c42dd8f891e4a0a4450f8f47262f090c98c4a1f81a61e0a118c2d107f2034c0318a1f262e08c42b993490f063d6a59cc2d101a62ce2118c0d701a619ac11885ef03c63da298bc08b281a0fe40e581b301ae19ac99785ef01165034031857326923f3c79a93171f1d4cbe7ec8f431f324c5e1449318943f034c0318229045e078c2b9934904863d6a1fcc0bb02da4f9c0e584050366018c7648ec11db25034072943b1d9a022414480c50d6a1ae43ce87910d3e1cc450f82d1265e3b942dd8eef07f24c5a997c0d701a6033c031866d08263b8401b836306da08c476e8573187b0f1c1dc4a1f880a50ec0e58ed901763b24a068ecd05123b0407281b300c6022406286bd0ede1e0435d877f0e421ae43c887310d6a1e7434f816d27ce035c06980cf0cda30f498b8eef0cee16ec19c8ee506aa104c7688037143e4c762b9822aa62f035c031866b0bde15cc77083d3265d30f62028c3d048a3b4261ec4052876072c76c80bb1d92503476682891d8203940d980630112031435e876f0f021aec3bf87210d6a1e743a380d701a619ac1218ec503c608ac2b98a1f1dde17ac2f88ee11dd20f4c5fcc53f08bd287e0d980cb0cee177419c85f110af0d3c15d43f9880a02ec76480d30f06090c76240bb82da4f9c0e584050366035c06780630cda188c30b866b04220bf405d8a1f1d823b64072828d2876215ca209317018a395435a86b70d7200f43ce879f0f221aac34486f3187a08d476294091d9a07841fc8225031e15cc0c985ef01323bbc125867717f130f60678951043a4d3c7664857880a072c50f8ed9051a3b0407280bb0c46185c10882fd02da4f9c031835f1da208e41aa88572639287e0388c3d143e514607293291e51513e0678951043a4c4e9a78f24a5a7018c95a876f0dee0874009800725a530f661e8a1ea56b018c35386d1256930f611e8c3d051a02ec0d9806301ca037472d93b928423a3479280fb2626254250fc23d187a0a3405d81b301ae018c3358a1f0efe1aec37a821d0446003c2b980c50bde51262228b3e943f08f461e80bb080a072c311861704220bf43358a1f289651245125337a66e088aa24c6170422035c30f866b0cee3d0c2c685ee943f08f405d84050396188c30b821105fa19b450f4c3d817610140e586230c2e084417e81b3019e018c336866b27763cc407280730d3e1a8c352879d0f221dfc36486e5289604c409b8c3d01f214a4a24544d8cda19ac61e832917dd512e37386cf0366033c031866d026204dc07c85232893063c0c981d4a88f1dfc39054459e4a502478e543f8366033c031866d0262074c07c943e8177511411e80baa5cf14fc06292e703b151160b693e703961014031866b1d823b64072828d288a0d7c9ee823906aa4c74438832f115d4c762028ec103963b641aa943b036619ac06292c70d6a09843ce93bf0e0a) (ReplayFast.packedGroup 6 0x16ec1868caa9eeb02ec75e80870366035c06780630cda104c770836306da160476e83c707721cc43c886b91eaf03140728ec09a2b187c30b859119891b7606781db03c2097c76645cb85a60a3495a4215842a172c36e828d05a608f4970828d0176033c9e386f70ede1af435380bb0366018c78980e9086e0f94062800300ed1b7636e82151e6129ae147806301ce031435a86b90f3a1e4438286f30552087c2f885c30ae6345236ec2150dba172c05d80d70cd63bcc11e8f7514d60a04143828f1e523c947a18b27055e17aa535c0bb1de6021c0d980d7019e018c3358f2d06b23ca40738a6b1e8617bc2f585730be20aa438487910de6087c9a6931294d73ca422293a30d0e3c9236ec21501763bcc2e5823d025a3d5c1a785cb01ae033c337866d0c46185c7ba82fd25aa1b74140828727ba3e2412f9421006e39bc2098fd3085a3f4420c84fd14d51b7698180ff00c64d1410f86f70ede1cd49a58fd109fa1b729a5c0d7019e19b42098fcf06c612a422083bca68b035c33585730bde15ec7ec46dd810e06cc36e831d02f51e263d087890c154b5698181b300c64d1496a821ca68b035c067866f0cda0a041438f9f1f12097ca1080371cde104c7e9842d1fa2106450d4f7581fe172c10a80630cde19b4335834705a23dd479c84fd25c20a041438f291e4a508472d8f3d085a106453552e180c606cca2792d58dee1dbc36893fc9eeb06cc06b80cf0cda104c79a80370952097c09c8f250d9e0a1c96a89509eaf172c09686230c2e0c9416982fd047a19ac5128e8986522852600c1e1061e0984128470b8f221b349fe45cb842a3c821fcc66d0cd65134193832d196108c6336866b180234241978c56842b08c47ba821507f2172c16893d91ee1172e1188f75042a02ec77d80e50366018c9fe86c90f3a1b840ec853f1ef90fe67ba8231042a04b406b866b1eda4d2c4f29344842b039405d81b301ae033c031866d07f23d5c74486e50dce1e443bf868d0d461b3437986bb0e16172c0398239042a084c780808701fe031400c843d06c6508a2e5c0e50366018c00180050266172c10a80c509524b6621b8fe88b97172c2548fa48b9700f40038003007603940d980d700c619ac14092e10552031410f81930be2172c2f592d89d133d5c07281b300c607640e981931d121b24367879d0efe1a7c38286bb0dea08f4039803b0006001c01e92e10a7e3eb2970c1b301ae032c067866b05020a8c15480c5043e09842f885cb015617ac7414e89836603940e981d90cd60fe416883471eae0d8405d8e8904723c040ca853d1d3a05747d84e89836603940ec866b07f20b441a38f5706c202ec03193890a7a4b8478b813301f605747445389836603fc9708132a667098480052e18cda19ac291852915313d5e1fc82d101ca06cc9ec8f571e9e4edc35187910dca076429f8fc49eaf02ec782808701ca06cc031940928163e1c970828728710fe605d81b326663d5c7808f0506b20fe27abc1b326660394031808701fe4ff49e686c90d9e064c0cb879d0efe0fe434f86bb0dea4edc7ab835927114ede0318235008201ca9c4ce6d26f23d3a118c66b069e08c416883471ee94c0e06781db03c24f227bac12d0176073a118c34f01ca02ec0d9806304620fe477d808727fa1b24367879d0efe1aac34f86bb276e03147ba8f45008251627bac0e50196033c0318f7500e600ec01e8e6326f202ac7b6827116493dd605d8efb010e0d3c07280cb052a3db49bc82b51cc60984380c03d1ee90fe607280bb03664ccc1fc8f010e023bdca048eff050e4ad611e92d28e03039405d81b301ae018c335823503ba4b4c95a828f0ede3c6437b930287f306cc99983f901ca018c04393fd0d921b3c3ce877f0d3e1aec37a87011cd23d5c01e823500e54cce072823905024b4a380c06303664ff4367877f0dea1b243ce869f01ca035c3358701047a4b4c039828f000e010474a930384423f7e2b985ee9eeb065c04c4e959f3250247b4470180c606cc9fe86cf0efe1c0404380e501ae032c0f08287056a0984a19825287f306cc03183f927fa1b24367879d0efe1a7c37a823d1d293d5e0d980d70cd63d2c0f08287018a08949648573049317bc7d94231869e02ec33781ad04620fe4043866f017606b403181b307f24ff436687910db203fc0c9930304913a5607281b301ae018c33592d300e60a04143828f000e01047a58221284215cc2f78f9887f3039405d81b307f24b4c14082871e02508477f43f9817608e411a88d4849302ec0d9806304921dfc36793fd026e12a4787424981ca1a941fc824891ab4e2478043f98dea1aec33780bb035a03940d980d7019e018c336804307f2103c21180a91fb63f7c12d84351f160a1c06243f98082001c7af88d504720fe246ac0e50366035c031866b25a60884146828f0ae63f442f7820e849319bc05d81ad0356018c038807300ea08e411a82491ebe0fe66798fa88493015406b80cf0cda103c20984231eae02a495f42318cde02ec0d6819301ca06cc06b80cf00c619b477d808701fe4ff436486cd0f3a1e4434f86d902f613f47bd840f08463de47be8f75079a010c03a40bb8366035c067866d0c46185c20281cb01760fe4118824905fa50547b98f21269e51547b593bf04be09840198037031e104c0c98f7b011623541aa944d1eda)))) (q (q (ReplayFast.packedGroup 6 0x17bc2b98c0907a64b2419285eb0be2034c0e78bf91f260a241a882431ec63f141718782a59319b43a587510f221c9439886bf077203141b1836905123f2e2098f909a3f4cac77f8f130512346e29f92649813092410a80bb18123c249688f04981330247988249042a4b447964c0987a6035c33585eb0be217bc2b981b300c6346c0e68c0901fe095a68dc0d7019e19b47e9853f08be1d2c3c8873107720d8c1b493ca9813092410a80bb039e2cfe9688ed4853b4e343a5425780c6095a124c215017606cc06b80630cd60a7478082491f3e07340058ed10bde03fc2b98fa507a6110412bc4a9026649fc1dd4249853a035c3358249259227947d94249853a09247d242558b76095c12a8013064605e259cc289061e005400b817f07fe095a124c0bb042a5034995829d1f060a240d98063018a1ae43c8873101ae033c33683d304920ee41b183692845092606b866b0ae615e41244a4b895219dc651429d81ae19ac4f2829c943f09141e9835180c64d5a14ec29d042a002c7988351042a503400592e1053a02ec3358a1f1de63c941af830f0cee319250fc0bb042a503499581b300c63e64a128b3f018a1ad435d879d0efe1c143908335167208fc13182a286a3085414e800b06a23cc2385c4a9271d173e10a940d1f1202ec99580d7019e018c336804103be006412983630b764f2a14ec21501ae19ac30185eb0016346c14e83550bea3f6214ec603042a035c33585eb00160d7c68d829d281a4b8405d8a1f0b9e3c647cc931304ee078c10a940d0176509478c81b301a6018c1148fcb05a20b8c19a8eef0e161c7a2e7c0bb042a503499581b301ae034c06780630cda173c963823f149608a49978c09006e078c2dd9426949702ec10a940d265606cc03185cf018a1aec3bf87210d6a1e74370866d05a20ce419a85c50df6341c0b981d2943f02ec10a940d265606cc0318f091fb2173c0628a1f258d173e33585c70b9e347a14ec0d70cd617ac14e829b25c6292c7ec52e385360a74513829b053a035c33585eb01760854a068a4b2849346e10a80d70cd6180c2f5800b06be503498192e31a42318468d824b1f3219dc7c452e3a81a0d5414c92e31f114c0e10a940d01ae19ac30185eb00164b841af80bb0366018c981932b0cd6253c6908c611a36175ca128fd8a6070d547ec868f06aa02ec7848215281a4cac0d98063258a031450fc23f0d723d4c9818791143e3b6436682d127f94d1e9af8fef08763fe29a2c6b501894c4e1aa830f15b94c0e7a98fb505c6287a970d45d05063e2295dc53f1eaf0f9422f4c3d81ae1c06335870094d74cac77f81e11ee922be2208f0e842b035c33582150e03500c2f74353861e329210ac215039a0d4c222c445051e0a447b944459f020a347ec4353a88208540e680bb0366033c03183531f023c647a18fd9167e021c06286b50f3a1a7c2228f9904be07949db8f68888b02ec78c80870366018c59f80c50d6e1e7c37e86d701ae032c067866d061e07841288261257605e40be801509fa3fe420784131fde10541b68fe3078e4bdc7ff4353a88208540e681b300c619b433584450e020d7c1a988af010e031435c87910e623d5c5358f211ee63dec7b68677187929ae9708a6b047208d47a552e1839a0d7c067866d0cd6076c0ee930304be3d2c33b8f251f2230f61aa84fd1a1129ae22281b300c6021c06286b90f221bcc0e6835f1eea08742c082d11f9e19dc61e8a6b1e7213f41fc4c3d8cee29ac1aa8c3d07f129ae04384450cda19ac6848a6b187b13f47d448af842a07341af8445017606cc067866b1df63c247798f011dfe19dc11c835504be22bc0ed8a6a86a708540e6870106be111405d81b301120d4c77d8f091de63c040f0823906aa29aa380c445288202ec0d980d7019e018c336870127ce3bec970932b102e031420986b926fe3c3c1b1836d0f223c343988c3ca5c302ec0d980cf00c6097ca10940903b6395c77b8085046a4df47ba4701888a51040d98063010e031435a879d0d3e0d4c3808f21276e5112380c445288206cc0318087018a1ae43c8873106a63d5c35d877f0eda1ad43ce869f0d5608540e680bb019e4b849a28677262613f47c8825b284209843808e78a68b021c0678f8904b6508413087011cdd4c4ea2081b30a6614fc7c980bb0cde19b43359421281206b44df8197276e397a970c66f0cda19ac7b98f7b1ed619dc27e9421035a398c0cb89bea5ab0c2c6584f5781ae033c031866d082600dc1b1836d04be3e2c7b58f571f1d0d4ea20861f0c2e16441a94f578b0230f21a9c0cf01ae19b410a81cd088a06cc0318087018a1aec3bf872106a6104c1b186b90f221cc47ab8f211e7a3cd41e693469eaf08543378547019e19b406b81cd088a06cc0318087018a1aec3bf872106a6103c20a86b50f3a1d1c3358f570cee0c3c6658cbb0a7e4ad67f485811ef93d5e7e98fcf0a7e0f3422c4353836619b47ab8353256a3f421a9c677061e0d4c19b4f578cda3cc479c830f0b7613f46554215842a02ec75e80cf01ae19b47ab8ecd04be00dc2098ee509fa3b240f28ec5046a19bc7608ee90a8e14fc5474f75a59e087a7abc21528763b2436e80bb1d7a021c0d980d700c619ac1438f751dde17bc2b9823d043e1bdc3b786bd1ead3dd610a8ec9050e50ec05d8ebd0cda3dd477292b589fa) (ReplayFast.packedGroup 6 0x19ac3458fd1069a0d24168834f279a3ce20bac4fd0cda0c3c0ba8029004a00ac06a825f1f95502e036817509fa4cbc049866d088e103c337841306da10bc0369389817619ac2f580d9266703cc301532f9fa24ed47e0417589fa0c3c0ba8f8f1fca4c9e048825f006e19b4223841282eb0c3c0ba9311888213f404380bb0cde19b49718093088e103c2098415006e0d8c1b6842f26224bdc12f8f92a5ef021c07483cd25ed4c4614180d904be03cc7c152e380c63ce47c88ff301ca024498d825f079a3dec0f2828d1ebe031411a804125771ae49c680769dbb50347c94ea989523bba525c6210c2e12ec336866b1f123b347cc84a90cee36d20b8c66b149502eea2080ba82df078c1399326817702ec0b781711e1d3a867708f8f1f9e03fc187817e9813002403a4b3fa81a3e1a345c4fd1dc90cae195940d1f1d09262198ffe842b1e443464199a6964cba0b8c1710492085405d81cf25a205bc7de4171842a05bc96c940d1f1e02ec99581b300c607347e7830f051203140cc86b50d6e1e743cf87470dae1bf40b881790026094413080bb042a503499581b300c6031435d877f0e4205bc12480cb1fde19dca05833683330854a06816f1f1e07347e7828901764cac0d98063018a1ad435d879d0efe1d1c39081711f9e0a241878fef0cee0cdc79a866f0cd606540e88cbb0a8a055c0a88ea082e305bc06b866b0bd617c479a92bb1fd105be05d8215281a4cac0d9806318124b8c0b78f191dfe3aa414580c482df19b40b78171195619ac658868b181202ec30f8617039e093c2e98587195105c634592e3181202ec10a940d265606cc03181cf049e05c4062828b262203fc76641719dba1a2c9718c0902e24c44999416f82de1a2c9718c0901760854a06932b0366018ca098199018a19b430b866b0c4212ec0e79389049d06663458199049202ec10a940d265606cc35b879f0dae05ec07f8b3f1db1504e0b7868b25c6302405d8215281a4cac0d9806302ee3b7498880c4a65f3e241458fd8a6230854a0680bb0366035c06780630cda073c127828b1d9a12a427e94331f221b3c209877f06c60db439983b7078e3e2a76ec6b90f221b3435a879d0dc21a2c1248215017606cc031866b039e4b447968edd03a64c449fe4edd8d164b8c10a80d701a6033c33684fd1dca104c997836d1db91a2e0cc92e3181202ec10a940d265606cc03181cd1f123f6414580c50d6e1e7c39d94130d163f42a09c0bb042a503499592e30366018c0cc8c091fb23e2414580c501ae034c067866d0b9f104c997836d1f9905be0b9816f1812173c12781cd042a503433686170cd6188425d933327130a2c76684a91b5e17646da53338b9e0734124821525a24b8c05d940d265606cc03180c50d721e443668ed5200312a4a1945cf832606649718c09049202ec10a940d265606cc0318f891fb23cc41458195032e03147528e6f0d6e4de4800879f1ea6098434486fd0b9d06669718c0901760854a06932b0366018c9a580c503323aa2961d32b0cda19ac9998cb102fe03fc9615333a84a0c3c7668677095214da754d2e31812085405d80d701a6033c336938908264cbc1b68f0c833302ec10a940d26564b8c0d9806318124d2c06286bb0efe1db40cc8f991f263c9475486770a7e14ca0ccc19901760854a06932b25c606cc0318c092696031435b879f0dfa1b5c1878179002a004c07f825104c250541e883cd1ffa3ba40a880fd1d693aa605d8215281a4cac97181b300c630249a580c50d6a1e743a380d7019e19b47c98f25079a13f429f8f9108b239ce20a840e833302ec10a940d26564b8c0d9806318124d2c06286b70f3e1bf436b82490196034c0678193033239cc9d69321061e504c0bf801301fa0944754826100b202aa990cf25032a3a62739c199032602ec10a940d26564b8c0d9806318124d2c06286b70f3e1bf436b80cb019e4ccc187932102fe509c00a80131ce6094413080ab282a0f3473e5333832602ec10a940d26564b8c0d9806318124d2c06286b50f3a1a7c1248f931e4a0f340cb8e6526f23d1c02080748333064c05d8215281a4cac97181b300c630249a580c50d6e1e7c37e8249052605cc99094270332001c0208e911e8e397c9998250833302ec10a940d26564b8c0d9806318124d2c06286b50f3a1a7c0cc8f3d079a01d2a1ac41508b150ce0318132a84f065c7928f1d03be09a4128542381ae032c067866d081e02b427e8e789ce70854a068c0926964b8c12480bb265606cc06580d300ba015473294131ce54c8610a80d30c3e185c0f19320a82b02ec10a940d26564b8c0d9806318124d2c06286bb0efe1c8435c87910e62092406580d3077215cc11782b505a20d3c19a541380c6031435d877f0e421ae43c887310d6e1e7c37e83c706ca0ee42b9822b045e076c168825128860cd2a05c34f05694f2e010822aa793188430b84bb0cda19ac6588ca309fa4f1e2548ee4a7130854a0680bb26fb4f9c40bc8171e314d7e2dd8406a6af0c9c0e9534b8512515a997c6b90f221cc41b1803700c60f1c98e83b8a6270b4411452e39812110c21a8ffe9813110460480d70cd617bc2b980bb042a503406780630cda0f4c971931307720d8c1b484131e714c4e99581b30e621e4435c80c526070a2479252e380c6033c06b81b3042a503405d932b0cd6)) (q (ReplayFast.packedGroup 6 0x3da6a24828900c6031435d877f0e421ae43c887310d6a1e743a3866b1fde3ecc7ff85d90bfe0cdc150ccd3054228fa64ed44900c6031435e876f0f021aec3bf872100de327433b833b066e0b441a78f6900de17742f882bb01e61e0c13d82b6993b512403180c50d761dfc39086b90f221cc435a879d0e8e01bc7f78fff0bb20cec19b82d1069e32747b4c573045d327603180c50d721e4439886b50f3a1d1c049866d271250541b185f10826276606682ba8d0f51041a880b113b23f6414586172666187c2c894490382021c03180c50d6a1ae43ce87910e8e3da43438c9d1fb219ac9ed8581061a332a9edcf73256b4f6c7b84c9d8de61cc42ec8c9c8d0f3f647e78f790d0e3e927b4c0b12892021c0e0835113b23f641458063018a1ae43c886f30e621ad43ce87470c2e4ccc30f85910cde19ac95a9365061a332c66785c31ed250e679a854728714d9605d866b0bb23f3c1a483591f794ad67f48c9d851602ec031866b1efa3f4c0f08581069a0b4411249d98162185c999861f0b220d440e080870cd60c3c1448c9d0cee332c4ec80e92569276633b944900c6031435a86bb0f3a1dfc3a3872113b20cea97bc36d01e610ba4ecc6770cd6185c30f8591199651244ec858125ee3df24ecc66b13b23de297bc66b199e170c7b4c581079a2fe47904c9d993a397e0748ffe993b3e0414486170c3e1644a248063018a1ad435c86bb0f3a1e443bf87470e621c847f79449193a3ffc2ecc063079a176264ec66b19960cec4ecc217147d1766049866d0a5a14941db845906c610542084351816251240e080870176185c33586211cbe3f641a8940d1f1e3e241a683491ed20b44176834f1d9a12ec79280ff09524f349c78173193a17646514351a5ee02c472f8fd9266602ec3358f6906a21114142828f06923db41ac8f7086a319b4049825f006e104420a81e504b6098430b861f0b2251240e0808700c6031435a879d0d561d1ca1383510846508405485ff13b214949ae936508ba4ad29aec5c50b924d9c0b989ca9fb3093c7ec52f79cbe02c4a2481c1010e018c7cc8f6b1f120a3c7b4935d0d9a02ec335834d05a227bc76693b51f0d2766337866b085e17fc05489d902e6333c66585c319a5276633589d89fc7018c7c08fef1f663f8c11c8043078e01da72fd33301623da472f940d1f1e50349a580930cda3e4ca1f80cd25ed50fea068f932892021c0e080632696031435d877f0e423e6433b866b0616510c2ff943f1f05510ea06934b066e0d3c97dc5fd05753da607380dd01d23e4c7d694211cf9397e0588325088a185c33693330c3e164404994490382021c031866b018a1ad43ce86ab1ed219dc97d825b04be098401b81e50822105472f8173199e332c2e18cd30bfe50841a89427807a027272fc41504c2018c06286b50f3a1aac30b861f0b2219ac04f8351284202a42ff89d993b227542e189d086a339f47318e771cbe0f342c0823506a14bee33b80b10c2e187c2c8866b1f1e3dac2c0830b19953da604980870cda3e6412d825f04c200dc0f284111ed2105497d8041013a3a0aa09cff90c3e185c33594128d0f08e434354138b224e14665533389fa3fcc07480b11ff251240e080870176018c33594131f220a2c06286b70d721aec3cf87910efe1bf436686f30e42509ca218fd1069a0b4499954439ff20c3c33b943aa87f17dc669543b9fe619bc33585471e7250e629f8cbaa84f0a2c05d866b1ef6509c7e8834d06920b449e454279ef6078414581c1010e0c3c33b825106360cdaa09c06301224c6c12f8f7b03b607941478f5f046a4e147ba53c980c6254411c8fc106b23ea250fc0e70876287a942c23905524a144a8536b8866018c1b4936aa713018c9b5c3cd07713f2e3ce85730e0a3f2c2f3533385da4ff4345531d84c24daa132c26504a14bde2078413082a0d8c97b52bba5760312988c74708b505d611c8f74816302ec337866d0cd64c742f580b10126103c9888412816319ac98e85eb02ea02c427e80bb0cde3f447f983490c064cbc2a38f390a7e2232997d29306b22cf298ec175016213f433786170c42111c7f2932f09761a2c9e484a90a4a151c64b40b1817619bc336866b0162024c223840f082617ac988c02b06da4ccc06c40b1a6220a24a0984fd038205d404380630cd61a2c7f980ff01d210dc06286b50d6e1ae43ce879f0f221d1c36b86fd0e6205e4a138ff3086e03a406880d5019a3f941e6931d01620942988c4fd0382021c33693892622024c223802b0825504e0368175017619bc336866b26220a24a098093088e103c20980d90bd60db4999d333085d504e27e81c1010e018c3358ff301d210dc06286b50d721e743c887470e62504ca13c5eb0bde17c42b98fe5282b10dc0748063079a117c29183baa827021c27e8ff301d207040318437018a1ae43c887310d6e1e7c37e86d70d6a1e743a3869f00da03440668fe5079a4c7412880b102f2502e0028074a63b018c0ed801703c20ee498e8f7a8163064c3378261281602ac05880590851502e7f984370cde19ac2168e79012e321c2928458a62313f40e0808727124c9c9888f8ea7133fcc21b92e31fc93f2e2f882a882eb05d4049866d088e103c337841306da10bc015938884af098c14f41779f1e3e4c7668441079a095a0bac17509fa502c0bb81730176) (q (ReplayFast.packedGroup 6 0x4cbc2f58ddb0b8a093a973c1c1017619ac1a48325016219b49738fd90bd64cbc11e87ec9cdb39b4a2ccc01017619aca2c4e6d83823004736824f017619ac1a483591ee24b9ea4080bb0cd60d241a792e6a90302ec335834906b23cb2973c08700c60a3c973547d8a7e07626ebcf210cde19b433585470a7e37746ec85d31bad39b605d866b18020d241ac8e6d1f894cde99b80c49cdb30040e080bb0cd60d241ac8fbd180202ec335834906b239b47b84fdb850e2542736cc01088e02ec335834906b2021c7ed82870afa3f041b4936b017619ac1a483590162021c397879f0e76100420c8f87284239b27edc0bb0cd60d341688063018a1ae43c887310de615f49c48017044930066008fdb1fa523be7ec8f730cda187c30b85810b2223ac47780d89fb73f6ca1cd44908621c027edcc011efa06fc043806328fa1c0422280c5088a02c405d866d0c3e185c33585911fb650e4a3fc58126f550e635b879f0dfa1b5c0df80b1010e50e2a3ec1bf180202c404380630cda19aca3e8445018a1ad43ce869f1efa3ffc33b8cb1061e3e4ca0493b71ec550e6a1c830f03c251340be547d837e300405880870176018c2238ff31efa3fa41b4828d018a1adc35c879f0f221b5c398857d26920ee41de8ee907a21274a378ffca8f71d1c22f54798f3e1ceaa36c09101b13026049840e980330247e78c01181202c405d87011fb5502e187940b02fd3f6e336861f0c2e19ac7f785910cee379c6588deb11ee170c1878ded1fb63e3a96ac063018a1ad43ce869f00ee001c7ba4fdb8122096c748c2b101b130066048fcf181202c40318c011d213d6e33b92d49d2302c4336866b1ef23fbc33b8cb1061e3e3ca048f5b046a2a62600c1bf0862034404384471fca3de414680c50d6a1adc3ce879f0d561b5c37e873b180210040048b391f1e508412d8e7704c20272600c28d019a03440438415082e10647ed8e77284201647c78c01015d3026058808700c619b430f86170cd610d41e68e910e0211142c88c091ee63f640e08581018a379c6f086b50d7217143ce87910e8e1cc422f852928d930267488701088a10d40438063037e302406254779ed6508473154758afa3e029bdc6771bcd302621a83cd0e021ae43c887310d6e1e7c39d86b50f3a1d1c34f80b10cda19ac1a98c090126103c209841506c6116c9bd938898130f3421a80b1010e30249c493850b02101c79085c317f10d4e3378547016219b47a194390a7e0d4aa36c3b707760d8c1b49461270a3fe2748c3cd086a02c404380630cda187c30b866b1d223dcc0e0946d1fb211142c88581018a379c6f086b50d7217143ce87910e8e1cc422f8529077551b621a80b1010e018c2238fd106d24b8c2be936aa5c71cbc398879f0f221cec35c8401018a106414392c39cde50847c44e91879a10d4149808700c606fc9718445018a1ad435b879d0f3e1a7c36b9475093a4b0c06a80b102da02ec031866f0c46185ca36814b05ea053c03a81ab00823a42961c087037e018c06286bb0efe1db435b879f0dae0344058816d25863aa4a04825f09523b140ed94451d9151d635c87910e621ad43ce869f079a10d4a33c06328cd51ce03186b70d721e7c3c886d70e6251ac1db52e3888e06fc21a80b1010e018c337866d0a8e51cc0628289051a4b8c7b58f21284214fc2168e63083235d2a39c44701aa0f3421a80b10176018c038866d0c46185c33586b70d721e7c3c886d70e6251ac1db9389093a51c4a36946f02960fcc17a82ff18da35241948cdaa8e315f42548ec8a8df0354311861728da052c0ab82f4a8db06fc0688087006603e4081825f02fe05ec1879320a8d706fc0588087002a0da40bf830f25c52ace2ff861f0c2e19ac7bc8fa50b2208e42fb8ab2a8d3031499c8132a8cf01d400483b6a8cb05b433581b526623cc4a31c2ed0699515e21a866b0bd617bc2f8857328ad5186336945f8126104aa2bc3bb24ce117a55cc5f10cd6333c2e4945695672ab455985d3157151661a483591f89515e9b38cc6a6b30a141478f6c9907018c0388f831ed608e42c09358990319bc04a8419085a19ac6418c870ba63202a2ac06f01b1514673e94211f253a0e7cc94211d05095636b86fd04a92796335843913ca3fbaa27c3d908b13d5e3358fe90bd617c47ab544d86460942604c0631811512e29c845e84ab0c3c14481bf010e0952a22c0630b0208d47ba54398d6a1e7434f8f9901224c6c7c093b71d2950d611c936585a64b4a999d3331fca10cc7f45333887610d47f9468785060a347b645db80c63de47c78fa50122097c11c81db043d0d46169938e854330241dc40b1a8820d4405893330d0e0a847ec828b289207040438063018a1ad435c86bd0f3a1e443b787470e621e049b2800b1f3e3f3c7e985d98bb217dc64e85daa6cb02c4a24808703820d44999868705423f641458063018a1ae43c887310d6a1e743a3830d286a19bc3359365199e50e464ec09300c619b41e693db0b8632729edc3cd0126018c33693daa86b3f4c7b4d2d11f89327622f845b0a4610541db836308210a860e08087061e510414482472892018c06286b50d721aec3ce87910efe1d1c3988721193a3da433b8337286a19ac2ff82a11f5950d63358ccf0cda024ca2480630bfe334c2e185f71f4a0f349edd38907760d8c29194350821) (ReplayFast.packedGroup 6 0x18846ec8349069a0d3c16882ed097627bc203827f1bd236bc1268c94880f0f34195808700c6031435c87910e621b349e58de9080e4f1a6f4c4a91da127be7c88ecd06d227bc25486d30e6e0eda6ecc4470656021c031866b1bd251746ec4de9888e0aaca06832b010e018c3358f891f060a0c6ec42ab83820aaa641c66d0cd637b46f485d31bc50aae19582ab1cde021c05d80630cd6031464186b90f221bcc7a5834d041e0b449d092b49e970cac1558e6f19060f34123832b1cde02c47a58f571ee620447c04f57810e018c06286b70f3e1b5c35a879d0d3e02c40b6823925aa01dc2c080051fb250940bf4f4b9f3e20447d94e6f888a4d641074c83865603440b683cd0556320c12d825f03ca09f401b808700c6031435a879d0d3e1d1c7378449079a19b420884150846116c2fb8fe29907185c30f85910bfe320c7cc4e6f9eda3d2c7d981dd28890aae0e082aa8d47034412f825b03b6098498542ab86560aac12386a311e32c941438f6c8d470aac05d866b11e20d341688349069e111c1e6832b010e018c06286b90f221cc437986a3080e4f247bd4407810e018c06286b90f221cc435b879f0e761ad43ce8747079a02c4335836926d6101c1db8573093a179c9d485f10496117c29c94848d47018c7d48369076e3e7425493b51da10aae05d866b11e20d241a7844701a20f34195808700c639bc12f825b03b607941308f571ed20a047bd8f45008208fc03b869f0d461e743c8872d0e124dac155857327853da6195808700c63db47d48f4b06d2010411a80770d3e1e743968685076e0064254849f01fa3b447d881511d393d5e06883cd017619ac1a4834f1cde096c130844700c6031435c87910e621bcc7ab93a9258e15cc11c936b1ef53d5e05d866b069a0b440688f6d1e9608d499a4e6f80c619ac7c18f6b050208e406292d51f961ad259fc30f146123c622380d1079a0cac0438063167e23c412f81e51cde3dcc7cf8f53050208e402092ba9cdf0cac04380630cd61a1c6ecc0c525ce15cc600c6030bcd2cfe22380cd01a20f34195808700c619aca2e80c50d6a4b9c3ce85730e8e179c2f8845f08b6520420a8f731fa23e7c20c841704724b14737931d1f9923c6223832b0162021c05d80631f063e2414180c50d6e51cc3cf849d0952127c36b8ecd0b9f51bc7cb432ba86e300405d85cf06552046336866b061e19dc658432b865630047b4832b180250340588063010e3f4ca268f928657300405d832b0b9f06fca3243538a7e23a2195c32b167e300405d866b069a0bb4168834925a20c946ec940d016219bc33686170c4250fc2a384bb1fb252142f5932f055e23c412588108657021c0318c010b9e0cac06286b50f3a1d1c7ab83531f9d3d5e6ec8f570a7e3cd22e7cdd91802503403780b1010e018c336940b0332031435b879f0e760d4c7c48fd926be3f4404985ce86a71aec3bf876d18025034058866d0cd60d4c33b8cb10a665226187853f1e49502e1e68dd918025034058808700c619ac2f585f12816521c79848bf883222faa43d46b1a35502e6008dd90cd617bc2b985eb0be250341e680b1010e018c038866f0cda151ca0593031e4a031418792e7110e31b4207841307120fbaa05c66d0a7e2fe447492c89bb33004a0592d11bb23ef2a1fc08700c63e1c14580c50d721e4436693fd1da94cee4cd81d89bb3502c60080bb0cd60d34176832528ca4b44a068dd92676093a9afc36926bd4f2e1db801506d204e47724b3f98024b4459f533b879a02c404380630c2e1884a2c84bb0516031435c87910e624cec336866b287d3766310940b180202ec335834d05da185c25d866f0a8e0c94a32940d0162021c031866d28b24f2c0629485049a37ac6ec85291b5d5216336866b196232942948c94a797111ca058c01017619ac1a682ed064a519403186b90f221b349e58ee501fe520e2548132a7971ae43c887310d6e1e7c39d83cd2816300405d866b069a0bb41a480cd01a201bc058808700c60da49b583b7080215cc25484150832179c9e58e55055e02baa2cc6210c2e12ec33785470cda3c94766853f095236aaa05d40b1f9e5164a058f5b81623fbc336866b1eb5502e0e08c01281a51640cc83cd28b2300405880870176018c06286b90f221cc4a058fd9290a520c7da54858cda185c335862109763b64254943f9b5e0eec2e98db4a817021c03180c50d6e1e7c36b86b50f3a1a7c1e680cd0162502ca1f8c00a90701bc1718229045e00cc2b9814b093a0eeaa2ccc01281a02c40438063038251647e78f8f289b0c3c14480c50d6e1e7c36b86fd02fa05fc009944ca8b3021c0319483018a5164a4282891f695216600940d28b23e1aa35c66f0a7e151ca355483a8b20f342238c01281a19ac35a92e70f3a15cc3a385e70be2117c22383cd1f0e3ed4a40c0b10cda19aca39830f0a5232c2a2cc44718025034043806328b252040629303a6063cc2a40d45918020f3403792e70ae608bc1718f311d8212a4a39545998025034058808700c619bc2a39459018a14fca35c66d0cd632946ee8dd9049a0cc47c45459879a19ac35a879d0e8e4b9ca1cc5730bce17c45fc52e78d721e4439886b70f3e1b5c9b5938928d63f42600d439180139b62dd8f86980351647368c01017619ac1a480b10cde19b42a392e71e4214fc6ee8dd911d2))))) (q (q (q (ReplayFast.packedGroup 6 0x22c77484bb01f212a46da8c9506622aca59fc0b1038e10c406a80d1288202ec031866d1ce63c3c0448289080a06440628ee101f21ae43c886cd02623f8c1698f7891ab02c40e38447086203441ff9441017619b430b866b0c4223546ec8f1101120a2420281911dca12ec07c84a91b6a3254559c32f271d235659f940d038e10c406a80d1288202ec031866d11aa10140c8803301f208ac2b9936b13de1ccc144877f1d9a1b3ca4148d581162cfca0683cd0162071c21880cd01a2510414980630cd63bfc1448ab313de031420a8417083215cc35a8f0d1cae179c3ce8059015e1a7c15793c511aa090c03b4b3f8162071c223843101a2510405d866d167e3dec6ec8f11051a02247a54b3f838e10c406880bb0cda2cfc20281910066097c7ce8289250b0a347b54f9d86d2022c1e6944100c627bc06286b90f221cc4a3883b6967f02c40e3843128823bec146857d13dd0ffea2080b1017619bc33683ff1e123f4c04792e50322009c0828ded01624f4c78493bb27ce018c21884471fa23e747e743ffa88202c405d866f0cda0ffc59f8fcd9e263b7604792e50322009c0828ded9f9a036259fd44107fe02c405d866f0cda2cfc6f68f0f011e4b940c89455020a3f326f6d44107fe1c0259fc66b28820ffc2f585f10bde15cc6f682890112018c21a81c7018a1ad435c879d0f221d1c398941487ff02c40e38447086203540688ded0512022405d80630cda031435c87910d9a0ffc7f18b3f1e2610140c88edd1dd13f8e05880bb00c619b4787840503223b8401980f9262604c259fc0b10176018c3368b3f1e2210140c88ee51dbb03e4a4143ff9bda022414481c70862018c06286b70f3e1a2422380d107fe3f2c7be8edd1fe50ffe04480b127ce02ec031866d1e1e3de47f2819103c20ffc07c8105003200fc7564fcb8162071c223843101a202ec3368b3f1e223dec7a5c40503223b9407c870b85a61c2a6f6c0b1017619bc3368f4b1bda50347c98eff086e023c9728191020a3f2ca2a8fcd81e606c27e5c0b11dfe1014766866d011e02ec0c881051d3200fc9f38063088e37647398f9d87fe3d6e1e684a900ea0edc7abd2f90d3d36be05880bb0cda3c247c4808f1b5d37b63808f4b01a2111c6f68e731bb2071c1468edc9e97037407494509dbb022c21880b100c6031435c87910e622cfc789857d080a4d247744e73816202ec3368f0f1b5e3e3a6f6c0b1017619b477d8daf1ed5376605880bb0cda3c447c88dafa67a064259fc0b127ce0fec559c08b079a018c33589ef018a15cc35a85e70f3a17c498849ef80c6022c34b936a8d473dcc7ec866d0c3e185c2c88fcf0b0237822edd3070e5d02c6a2080b0880f018c942426586aa315a058c2651fd21104058423187f208c2195c43115e90a6e03182390d4502c605885db04ca02ec335834d053609fc19582d1010e3df41768ee91fd203fc0de870a8657176c14d827f017619ac058834d05a2021c031823912a21bdc3b786bd0382031214dc0b10bb6099405d866b069a0b441a4834f00c63e4c048931b164e097c7be826103b608e4140930a816309947e9829b080e099419580b1061e19ac3368cb1195617fc6f68ffe85370a6ca0682651f25101e1328407010e018c2ed832b0536503497080c50d6e1e7c37e86d71dba3f4c132832b0162021c336830f110e05fc0be801301fa064c128826104ce098c75a8e7d1ec62bd402d80cd015523ce30f86170b11101e0df8fd28537101c2ed8265016219b47be829b1fa5101e2ed82651efa3e4c7e9828d0122097c12d81bf03b6098420345db84ca0cac7d64265886e099214dc239167d099614d832b04ca176c0058ab3041d176e14d8fcf04ca0a6c7ad4407810e018c06286b90f221bcc0588239258e087416883f8855719b433589ee84cb0a6c05d866b04ca0d3415582df1f790aae1958fa5017619ac1a682d1010e018c7bc8239050207049d180c5273e3e3a132c29b065602c404380630556101ca0692e103823f3c7c780c5061e1adc3cf86d70dfa05fc0098264880f0cac301866b05360aac2f5832b0162021c031866b01a207047bc8fcf051a08e406286b50d721e743c887050de6101c2b985e70be24b14154826107f2096c16889511f1d101e7bc8063269a176a155c32b1f490a6e19580b10cda187c30b866b1bb217fc14d800b041e16447b48c831eda16049b88de0853707046ec8407281a0664058832b0bfe3d2c15583cd010e018c33680c50d6a1adc3ce879f0e8e1cec14d8fd91f1217dc9af88f308b639cc7e8429b9bb2101ca068199010e018c06286b70f3e1bf436b86b50f3a1a7c058832b0bfe3d2c1e68daf061e0a6a6d7c66d0cd636ba203c32b1bb217fc058808700c6187c30b84450b22101c06281bf1fb23da47cf44078c2e187c2c885ff079a1ad43ce869f1eae101c7b4c5f71905101e03184071f013d5e30b861f0b2219b43358f9f1eda51fc7d94dd986560aac57a4407847201ea155c1c101620cac155940d080e002c2ff8f4b03320f340438063018a1ad435b879d0f3e1a7c36b86fd1bb20c3414dc0b1010e018c336817f195a00140098077053609427a5c66d0cd6503c7d98cab196237b62e28cac9bb317fc336866b1f123e0c6d7cf9913df17dc33b8dec880f070422382ab281a0f3419580b10176018c33686170cd6) (ReplayFast.packedGroup 6 0x1c0ee82d3013a3b141388e5491b7018c7688c951ed91bd6336808f0176064407c84051f3a1bd20bac2a102ee02c49f38175281a3764202840f1b5a4d2c6ec866d011e02ec0c880f9080a4d1c05893e700c6236c04580c50d721e44366900112a3327477748db80c63e447728089095251a2198cfa91f0616ec7d94175838e0a842228177196a023c202840f0cda02ec0c880f9268e018c46d80c50d721e443668951054205dc2228cb5080a236c336808f0176064407c86230c2e0bf4207934702ea0cc49df8261167d236e31086170976187c2c8808b1ff23b949c284a911b52cfe11c86170c3e16440318ea9258e4b142c09367064e4cda198cfa927ba3b446f4808b271d05d665a8405081e4d1c0318331167e397c7d4808903c24e140ba4cb58c2e187c2c880b11e323bec2c080b11e0208e433586771561292e048806304be076c0e38f74854305dc1508af4943f50d477049ef9ef650d4772440f81ca039c794433186d210ec04586870cda023c05d819101f2101403180c50d6a1adc35c879d0f3e1e4434f86890d9a1bcc198840f12a3520c764440f8cda023c05d8191020a03e4202806303c2006401f8e9d1d0e08e41698950866319b404780bb032204147c18e99270e3daa150c1770176018c33680d101aa10c4a2081c7066210140c8803301f2041412f891b05423e947f28ee11d5a022c06286b50d721e743c8869f0d9a4e1c09893131ef10a860bb80d10cda02ec19881910066097c48d8105038e0354207822b0ae60a8248dd45d25c23e0a150c2a11f263fcc7d68089143d103e068866d017605dc19881910066097c08280f9080a071ca20843100c61a1c5258089018a1ad43ce869f081e51047be8eb5270e3eb2207c1770d0e071ca2080d10cda02ec19881910066097c20280f914960224311861705fa3f2c1af8230866302c40e394410862018c3358f011e223c4c7878283011627bc1e68369018a15cc35a86b90bce1e743c885f10e8e1cc422f83b70a7612a478b8ebd02ae3c120bbc0b127ce02ec031866d066205dc78493d31fb2023c0c893bb006a103c044828b0b763f442098fcf086251047e983cd038a32d2207cdaf02ef0cc405d866f0cda05dc48d940d1dba3764049840f08264bdca2a491b923605dc05d8edd07fd1bd60318eef1f323e040e182d315661b3c3bf86f5047a25427cec66d011e02ec0c880f9080a02c49f38063011610fc2dd8f6b1d9a0b4c09886cf0efe1aec06280e51e49397e0e3866d011e02ec0c880f9080a018c7cc8ab301125124367877f0d76397c0624f4b8b763e4a48dc6170662187c2c8844502ee02c405d80630cda19ac0e38f4b0126104c01a836306da4ae47868f1926fe0f1c22186770772246c39887910d72514a7a5c17701763e7476e8f4a9d5319b404780bb032203e420281c71dde3aa47c082d31cbe4e3a7cec331038e11140bb80bb1dba03a49a380b11e323bec788858113dd3b76337866d1db93766058937c82ef05dc6ec80d506623d2c33680d10176064401993229eb73b349e68f249e9702c47894dd982ee3fa430b83310c3e16440bb80b10cd618847ff8f131efa160420286771dd212ec2548dca967f185c30f85911a3e2cfa0bbc43101aa034419880bb00c619b40748177038e3764a06934b07fe10140c8803301f23e3c7708089018a39ce11486b905a24e4a6ecc177038e0cc422280e90862034405d80630cda0ffc2028191006603e412f8f8f1ef23b8404482d30d252ace0318eef192a3e02525c43101a2018c6ec8f6b1d9a022c16980c526724e6a1ffc0b11e1d0a861e680e90862034403189ef1bb23ac4044803f196905de1988ab3080a0d4406a866d01a202ec0c88033045615cc12f934b079a03a42188063038e05dc5258089018a1ad435c879d0f221a7c39882a082ef11240e380d10cda02ec55981910066097c9a580e90862018c1ff80d10cda02ec55981910066097c0e3840501f205da6d6c1c31dde3b9464ec5bb1d993256169813086a31014311861705fa187c2c880d10cda02ec0c8803304be4d2c07c8035079a03a421880b127ce018c31081c7089212ec208841506a2292c04480c50d6a1e743a3845b08b214fc64a85c31e853256336866b1bce14a46d64351a6960f3407480b127ce018c64a8d1f0112031435a86b90f3a1e443a3873108b232742918eef06a23e0268fcf990b023daa64ac6170c3e16449a580e900c62cfc1ffc08907fd2cfe3358f991ed63b3433b82d318952ace0748431019a02c40318f1905222acca06932b1dfe071c06286770d761dfc390830928852ace0588f190cda187c30b866b0b223bec2c0937b11ab02c478c8efb0b02185c30f8591052203a421880630cd6071c224867712360ffe06286b50d721e743c887470e624f6a198c0b1017619bc336944106623c247e9808f25ca064401381051bda02c49e98f092776018c21884471fa23f3c1b48f5a866302c405d866f0cda0cc47e6833107fe02c445f88d5156619ac2f580b1017601bca2a92931e1e0ac40c64ab386621c0246ac66b0bd610d41e688d50e0122fe337866d011e02340498e57085a22fc78848d58162071ca06806f0be2510405d806328aa4a4c158818d1a3e3bca198c3ff288202c405d866d0c2e19ac31080d10862111c0e38b3f11aa3c4c7f984050322)) (q (ReplayFast.packedGroup 6 0x2f41878fd31e623f3c0b8c3cb17f103062189351018a1ae43c886f302e23bec0608f0e82e310c49a880c50d721e4437986b70f3e1bf436b9351019a0ad413080bd061e3dcc7e780c183c215f411240bd84a2004c0f0817f09fa3dea05dc66f0a8e002c1ae93e3001602ec00586170c420c3c0ab815309622bdca4240bb82a638e2058c6bb0efe1db435b879f0dae10c47c48f911dfe3e3c7c98f2509fa14fc298849d093e173a005c17702e20fe40bb80bd012605d400580b5017e05c405880bb0cda19ac77d8f0101823bfc1a4834d04be0d3c16880370536104a060c17501623c0477d8239017a3c3c00580c1016a02fc0b880630446093c9bf934d0d2a0f347894223801602d405f8171017619ac2238349069a17ac1a782d10be2101a05ec0bd02ef101400581c503763b0205ec175001602d405f8171016202ec031866b1df63c0411c80bd01222c9c12f826106920d340ed930e817b08e40588f11001602d405f8171017619ac6ec8eff06920d341a782d1080e02f42f886f70bce1dbc2b987351e264dac787400b82e205dca20822305420d4400542a182e205dca208223017619ac1a682ed05a20d241a7940d012619b415092e503220ffc76e819301f2111c7ad828b049d0a8605d817128820aac111c177012602ec33681750446064401a84130862111c73782a0844705dc0ba81710162018c30f86171df63c3c78082390502088c12785910886160453587f9274505dea20817102ee02ec335834d05da0b7ca06840f0b8e02ec0b8866b069a01c49f245c781624f9c77f824d1e263bcc75e866f0c2e188425d854728b63c3a207c17102ee02ec335834d05be0d24207836107ff19b404780bb032203e401992e5032605c4335834d05da0b441a4834f281a01bc0318edd1eb60334218808925d603141ff8ec0881f05c40bb83f981760aae335834d05be02c4782417782e2188c30b8177055610142078331a7ee50c41ac82f8855703940588ef282ef05c405d866d0c46185c335817706920d341a782d10556023c20292e503220be40c9803301f20d6412f88f11eb50aae0b880bb0cd60d240588efb050231347804177817619b40bb808f032200cc12f82ab02ea05c405893e700c601c433583f9049e0cc4221843f272217542e385d71f1e08e451f824b250d0fe6155843102ea2bd2155c177054319b404780bb032203e401992e5032610140b880630cd60d241a6825f069e0b447ad8089018a1ad435c879d0f221b8436681d302623b020bbc17501623c047888efb02ee10cc7894177847202c4788808b02e202ec031866b018a4e8c35c8eff0f221bcc9c0834c82eb05c405880bb0c46185c3358349069a0d649e882f882e302c405d80630cda05dc0b88f091f3e4f4c04784050322103c019803501f205d47e8841308223f3c2188447082a36bc12f81991fb202240e286f5018905d6058817127a63c24336808f0176064407c8027006605dc207808b02ea3dcca06891b087a0a8403183ff018905d6058817127a605d4150c1b71e6105d60bb81711f3e02c4784866d011e02ec0c881051d4a103c9c3869f0f3a1ad4140808b00c650f20b8c17702ea0a84a06891b06a2071c3368093016202ec03186170cd618840b88fef1f4a3c3c7c780e7080a06440448035082610442188415018a3fa42ff84bb0d6a17dc15586770f3a37443a3852308b905c633680930176018c30b86210bb20fe49728191081e00d407c8105082610442188415097605c437786f5018a02243568ecc8deb018c35a86b90f3a1e443a386cd0dea520c77446f5879a17dc22d46ef80c63e6475c8fff011200fc9364171832602c49f3866b1da237a474e8f831f663eb433b8171007e02241e6824b28022c840548e6887f302c403183f88bb302c4031840507f33c049958f1901ce110c06286b50d721af43ce87910ede1d1c398878101623c642218f0101ce3c4c2ff85d905550d462238af48543071c0bb868701620a847d28f0f1ef2039c2028a1e854305dc0ba8687044619b404980bb0c46185c3358621054210140c882fd006a104c1a88ee91efa3ffc25d82d30cee12a461842a18d0e088c05880631e323c0477d937f0886039c11c8a6b054251841b68f0d078e4b5434a800f043d0a860588f1908864dfc77d866d0c2e187c2c88a4b1e2623544764223816202ec0318447264e518401a836d25723c347808f0f1df63bfc02183c701ce08e403b869f0f3a1bbc2be934c82eb02c49f382a1044650346ec84051b5a0a84111940d1bb219b404780bb032203e40198177081e10149a5817500c60fe47728f9101121bd4062843113ca3fca37ac06f07ff018c73943f98542088ca068dd90cda023c05d8191020a03e40198177081e101405893e706624d2c031808b07f2092406243f981624f9ca06806f00c61ae43c886cd07f216ec989939a87f31ad43ce869f00c63ae401f824500e5088e0e38177054205d422283ff081e101411189ef1f49088e150844502ee05d41ff84050c46185c17e86f50446092621f824884474efc130808b0cda023c05d819101f24b940c9840f080a018c06286b50d721e743c886ab0d3e1b3455988db04464d3c04c8e6300e609c49d742238116018c06286b90f221bcc35a879d0e0a1aac13080b127ce08e415292c70b860fe47ba822307f6) (q (ReplayFast.packedGroup 6 0x19b462b8ae306aa099c72d45c78cda3ca4734819709fa260a207c66d1f063994792819706aa13f44cb4265801619b47168e311c422bdc1878264812f025c7b5830f01623db4336835f1e420d5427e8c5682fb188c30b82f506b608c204bc0b1017a1a1c1af809701e2019c0df808707fe0c3c0f084490d6e1e7c36b86fd04a209849b4840f032605f40bc80ff0d1511262098fad1e7a03aca1e44138866031407780ed1e51103e078936287ff19bc2a3866d1f063c947c98355048f13f429f8d04812f02c41af866f085a06b413c866f0cda151c123830f09fa260c63f8ca518ae2b8c04b81d11cb5091e33785471f0639947928f9308320d5429f8cea817b002c716830f048d02c605880cf036602f47848f111df6022c033828d07fe0fe478c94092842096c21f8ef71cae0984023840704aa037c779440788323c4a1ffcefb051a019c788808b0366035c067866b0bde3c4c2b98433080e5024a10825f1dee395c0ed823707fd101e7888f130866035c33585ef0ae6022c77d81b3080e03b477944079dfe078414680670016387406286b91e0a1e443798153044a0b4c75e43ff81c63dd21a8c067285d0a8627e881105410c2e33b853f1bb90aae279854a848f19bc2a3800b0cda2bdc7238e21044714fc65242158cda2fdc5f783fb17d502f605880bd1fa23dcc06b87011fb23f3c2c086170c3e1644337866d1e6213f435185bb1f124b0ca108197035a26da05ec0b1017a035c3808ff9270a185c30f85910cde19b433586772826379c18781731f222744a1081ac82ef08dc7ba40bd817a073c05840bd8c2e02c406b87010c460aac0a982f506ba13f411840b1816205dc05e8f191df63c4478494210cde188c30f86170b223c3c2c0821505fa3af4169842d061508560bb800b1c3a054c78241778162091c0bb92c328123d4c0238f7300ce02f49e08fd1010e1114048825f03b63f3c1b482151db203fc0de80190d121e7c35b80c501c63f4a10acf73017a3f647e785810c2e187c2c8800b1c7202c412392c31fa25084337842d1fa6053420c81af275a269a0bbc0bd088a02c4311861f0c2e16440bb82fd042a3dec7728ff9270a0b4c11142158cde508421680912812096c130825f010e185c30f8591268e4d440ed8247042a0d441ff94771efa3d1420c80e3008e4dbc79043ff8cde10b433582d31dd239547708419190216041978d8086a35084123866b06160ffca3b83511ef90c2e336830b186d0ffe33585811fd239dc1a8c419183a174c610430b98920fec60d4215810e3bbc7ff8e831d2a3fbc07f821482ef02f4058809104be05dc155c6170c3e1644005866d0cd638a47268e4115ee51fa05ec0b10122097ca10800b0cde188c30b8621085a02f47878f091e22387477d8f131cae05dc20c82fd1d7a12ec16984a9182d02f6058866f284210b4048825f048e002c33686170c4202f471c8fd11fa64b0c7e78177083213f476c84bb095235ba05ec087017a02c4048825b04c2097ca10940926a24ccc155817706163dec7728fe51fe639e414682d301fe12a4071938e8617185c31182fd0122096c30f866b09fa08c4157858d0bcd08561b480470832038c04e8019042a1aba155c00b0556390a0bbc0330052188c30b862102a60bd40bb814a8557002c7148e471c4a384414680470832038c12ad36d013902c605880bd8382071c78440b1855602f41fc80b11fa23f642dd84fd0d4502c630b80bd0c3e164415583f90c4602c417e830f04aa3dec7728ff9270a0b4c5fa4255855602f41fc86230c2e02c417e80bb26560c3c9a3935106160d447c08f7d04aa3c821a8c2d31dc23bbc4a885811a290c2e30b861f0b222fdc5fa85bb1f0215f47f742ab817a0fe4311861701620bf47c48f6b1d9a0b4c30f86171f1e164468f822386162fd205ec6230c2e02c417e80bd1e123bfc77d8ebd05a6185c3108f0f097612a41848bec817b02c405e86230c2e0bf405d932b0cda18849a88701086212ec1118fd11ee63f3c76c8fd306d212a427e8c2b1506085c1de817525c5088e380830f0c42185c25d84310cde151ca42868b09fa03fc7bd8fe505361c2a05ec6230c2e0bf47c48f911ed63b341698ecd0cda185c3108f8f097612a427e8c2a816302f405883f906a2088a150c66f0555088e30b861f0b22088c07a866f05423f447b98fcf1fb223bc2c085bb198a05cc9b089ca85430c3c1508ff90cee504a150c30f0cd60a842dd8677199d0a8630b861f0b223fbc27e82a08557151c1558ffe87f3205c37d4353957233321a8c0b108910956076941904a90aae336830f1022329429f8f42854319b4187881128ea32a2111c00b0cda38e47218e4d061e16ec57b8caa816301b405d800b0cde088c37d8f111c3a3c4c77980f501da02c406c808d117e151c21683fb0a7e2302111c701017a02ec058817504460a6e7f980ed1e71088e18780c10cde151c30b862109fa52140bbc155096105d67e980ed1e6103060058e2101da391a05ecf93001638b407a8eff1f2201b405d866f0cda3c9407680b101b2151c27e8352817702ec14482871ee502ee9428f8881634d4421880cd2656031435a879d0e8e02c405d80c105a202f437d8f091e223c4c77982310a7e0fec22e85f1057502f62189351018a1adc3cf86fd0dae1ad43ce8747019a0aec15a85f104c2) (ReplayFast.packedGroup 6 0x95604582548027025c20286230c2e0bf41fc80f500d6175c0b684b90cde187c31080bb0026022420781f5066a0d7415a823104f64ee4026816501020fa41bb8429038e1c0493d843101f21b5c2ea81310d9e1dfc35d80c505360fec10a45d585a63dc210ac21517f90cd61fc860f0c2e057c19a84498cc60c1a19ac3f902be056420285d7069e0cd47bd93a51e720a6c7728ff31d623fdc16980fb0a824cec0984335869e0fe430f862303ea03d4009808900d610142eb816d0972023c337860f0892013404083bf0d5a0ae405785f1082a10a42b683890e02096c93d81c701f21b5c2ea833505a63c840768f7c866b187c30b858d0bae04c436687910e3e0cd41258adb13ba166456c46d78112175c7648ee91d823b1477081e101da08dc2be8f748d5b19ac15786a3a806179a224c66f07f2057c2a5815901ea004c044806b080a05b425c808f0cda185c335862104f610b40d882b9031e17c400f80f9096a02041df8449049652141fd8c870a5a31f2224c66d0cd611245958ae3065e2b5a207c40f012d095618582310bae0ff41fd8ed5038603142ea86b5000a1e7412a874708b639f2224c5d707fa0fec22445d780ca019c7644449861619bc0d894110892175606286b50d721e743c887470d9a116c09882d31ef9112633781b128223ba472a8ec11d0e03b40228254881f30f49ef4013880a3e447b58f2526023b347c9808b00ce0b4c21980ed018a1ae43c886cd0de604c4033866b01f2004c95c822501ae3f7a1fcc405011e002c7148e431c42386414681b905a602c604580670016391c0608433018a1ae43c886f3016208940ed81e104be38b2058c00b0afa390204bc0b11e22025ca0683f91e1e0da421d8f091dfe0a249958f1307963bcc034866b037203b406286b50d721e743c887470e6250e41dc422380162bda058c0b11fa2025c798940d1f1219bc3368fd30a8e13f429f830d194902c6058835f012e50341118fa91e723e441aa830f0ba90ffe0f1820c854304f408a4223812e02c41af940d04460a841ff4265828612da111c09701620d7c13281bf281a246c995866b15ea033420783ff0446175c02684490d6e1ae43cf87910dae1bf43988b391802503411181bf00de15cc35183bf01011a8e12d83b91fd23cd427e80ef0bf2521a132d40d04c9176612d940d00de3c947c98f8f01da0f2c034836907721cb43ce874708be116c2a084171f2e3e2c02983e901010c2e1858f3d01c6396a185c0ed01be39f2128d40d1e4a3e4c9998f8f01da0f2c034836907721cb43ce874708be15040af8f9682e3002c71680c11c8e3904144843300d20da405ec3cb26a902c604b940d265607040588fd109fa10f40058e391e6250347e981751f9e51ac29f8069018a1aec3bf876d0a6212a424f8ed902aa3f5a058c097281a02c47c8830f0016390c79c866f0cda185c31085471fe650ec29f8ca50a5a325c2588155097502c604b80b1281a02f41508f92817b19bc2a3866d0cd613f41508f9906163c92058c1c1012e503499580bd01ea088c12d85d901620ad415d82610be209447e2817101da3cb20b8c0c50d6e1e7c37e86d70d6a1e743a384fd0d5a3c940b88f8e84a303d415a8261281a1764111866f0a8e070412880c50d6e1e7c36b86fd0d463e4c27e86ad861e4fec009817e8d470704a0686170c4213f411882e309763a84a42830f28b102c6a0685d904b6088c1ae82510161176614493031f2613f4a35425b88764b62128c66f0a8e503430b862104b609447c9425ba81a185c31080ed1e4a094618784fd290a057c25842238cde151c0348f8f1fd23cd4187853f111102c61ae80b103825034995860f0cda187c06286b70f3e1bf412d85f10ada088c7c98f6309fa0c3c0ef8ca7146207ec12842238c3e183c2b680c50d6e1e7c37e86b50f3a1d1c3378547281a19b411184fd0bb228c4a448a8e8bb319b427e85d9061e077c12881fb194d17663368f250a7e2fe42d88dd4844719b47a38f1d061e13f4111425b8d6e1e7c37e86b50f3a1d1c1ae80b101ea5034995806f0cde19ac2f582b901a2098413d8095009a020464682ff077e06ac11480ad03b610549fd94511e4a14fc22c40b180de0bfc3c140978162025c7848efb0d0e3c0477980eb1e22022c0dc8067115e031435a879d0dc20d5477980eb28fa3c4a04bc0970162096c7e8432b80d60144040425b9e623e7c27e835f0cde19b47e985470a7e0d5c68242158cd608541948c2082fb170c6f3409781620d7c04b868702fa3dec7d48f3900ce0d540758f391ff206fc043866d0cd6512433b80c51a12319435a81730f3a091e37081d282fb02c40be80b1012e187c30b858906be19bc2ff8547048e3d0c79e84fd1ed1091e2ff8355048e17d499f42478cda091c7ff417d86be002c0be8e30812f025c048825f03ca096c13080b10d0e06fc04385d91ef63ea47af8f3900ce08cc1aa80eb06564b1a2ecc0b1012e024412d825f03ca0984195835f0d0e06fc04385d70bb20d7c0be45d9801638a471093292732019c1aa92c68baf19bc336866b1e5213f42a38fad0a7e341465283291bb9025e05880971f220c3c7d4835f1e720d542eac66d18ae19ac632866f0a5a149462a93cf18b1173e35d80c482fb188c30b84fd02fa08c42e3c15305f9103e3378279035a103c18785c709fa)))) (q (q (ReplayFast.packedGroup 6 0xd540af8ff70a8a12d4250853d19f909460098175281a246c1af809704a205640af818d00ca070c12d81991d1a3d0407d84a104a5066630b84050c4212d4337854503860954075835500ca022c047866d0332063c0c992e884ab19ac7d884a10a7a33f464b83291b810666032806f006603e411482d1033204c2129c13303331b3c3bf86bb033106360458013281a246c04b8405265a063421d8ee084a3022c202800b1c624ca470c8e2100ca070c1aa82511c2a03ec21e80c50d6a1ae43ce87910dc21b340ec813102660b44291823084a3002c7168e312772384413c826706122b720bac013012e10140b6800b0bae05d49e98e391fa23dcc7988f9f036e056404580eb05023a9407d815f1fae50dc124c4a128d105d604b84050bae004c00581751c863dec7d493a51e723b940ac82d301d60d54758817102be1b247fb879d0dc207642a08ff282eb025c00984050c46185c17e835f02ea057c30784488333022c20980c51f5a03ac79e418d880a3b0476881b901d60d5406286b50f3a1b840ec853d1dd905d6118816d09720ff40458687080a175c047800b0cda38a471893291c32388416981c306aa031435a86b90f3a1e4437086cd02e238540829395031d05c607d81308027004c04b81711fa23ed40b693d3001638e4207806f01ea056475280fb02be3f5c04083bf1e6206dc032940d1f123f4c0ba84330a82063425c82290b7600cc7ec92b901ae3f3c2549456831b019416882ff02620aec36485f10f3a51ea0b8c013281a01bc04b840502da188c30b819906ba0bdc0c684b90f0608a4117827b02e20084019857301e6020495c82bb077e035c0d985f11f8205b425c8231011e022c1fe824900ca3cb47e28fbd01da4b245fc4249880a023c7748ec11dc203b45fc80692591066604b801300de094411480332572185c202862102da12e40b880210196057c25a81590366035c047866d031e08bc2b980370f0619bc335854703323ce47728ff70a7a12846168c97065e37020ccc193281a1014129819912a201942fe82bb069e1114124808b066a4ba2129c66f0362185c2028621096a183c24a806f01020efc0c9861f0cd6096c2f5833907d615b42f883ab0bb202a414480650cd617ac2f8808b0cde151c12a82531e82128429d8c9704962c72129c0ed04a509560328fe91d6a175425480fb250105c6009940d012e002c7218e2d02e216ec72642518026503404b840505a209540ac8251274a3e447728eb10512019407d81310d9e1dfc35d84051dca0194a068f9101124e9414d8ff3086e0312222cf250b763d0a1fcc5651b6d094612a80f505fe0aec12885fc866b4af40768f4a84a7031435a879d0dc21d1c0ea8bf90a7a3ff2128c255012e103c009806f01ea057c337854b01160bfc15d85f1031a09840ac860f0c42125404083bf05a2101430f866b04b60fac0e3867707f2115c679856d088a035c2f783390ae6019419a82510ede1c0c12981df1e3a36ec7b346778c2e025c202862104aa004c07a815f096e0bfc15d85f10606503414493031d9a3e5c128853d09422a142d18dbe88af19ac337854b0c2e101431084b704b6022c15d85f10c1e12540c6808f0c3e0fe4679856d088a035c2f785730672019433b80a907560d8c34787910d721d2c3b580c50d5a3d0479e84a10a7614c41fd84568d5b096c0768fe91ffa12a429e853107f635c2347c0650e621b341dc813101f63ab233bc06504b6022c05692cd082a1b24367879d0efe1d1c35d8733018a175407684570a763d022eac0650cd617bc2b9825b26923fa219ccee91d8203b419c4445811e19b49728191015210fe01a83aa87f3101433781b106164b9406b833900ca4d0c96643399dd23b047768ee10a7a01a424f945684ab004c04b800b1c8605c4726800b281a38b42dd843f0512101470c80651c4206e40458e470182031435b879f0dfa1cec12a818d04c2094c00b81df0806389420c8cf31c21095635d877f0e420a240058e2103720b441a78677067105c60058e210372022ca06806f011e19b433581710ae617bc11580d70066064205dc00b1c69004e04b80131fa2002c71c808f0cde19b405d942104be00cc0c781b102b23ed205dc08b1e6205b49e981b7080a175c05d8fd302ea10cc06286b50f3a1b847da81b7001638e40ac815f1d4a3f5c2a08215833e07520bbc2150461004e04b84050c46185c17e83f9081e004c22280f500d605b425c808f0cde19b404083bf02ee4efca10825f04c200cc0c781b1191a056415d85f104aa3f020bbc097080a188c30b82fd002611140bb835d0ba9103e027840e8bab0fe407a92fa881f023c337866d169105de1fc816d097217540ac84050bae103c7bd93a51f220a6c7fc8f5f03c20224347857b02ed103e2eb808b12a209240e186ad0b763ae495e80fb081d1ab60e18f6b1e4a3e647c98f4705a603b42bd8237266d17561fc815901ea4f7c2ea82730bfa0ae22eac1b302da12e4202808f0cde19b4335830b0362063c07c840f1ef63ce47fc8ee51d6239e41698677033a25e2207c5d70116254412480c50d721e44366813105a63dac2dd8f80866b1af436880c5026203ec74680ed1d69004e04b84050c46185c17e83f902da12e4047866f0cda004ca10825f085a00cc0c781b1191a05641188fc1042b0fec76a85d50429) (q (ReplayFast.packedGroup 6 0x1d203dc06300f505e60438178843b019c10e409d810a02720bdc08702f505fe043817e877301a41dc4099810a0262201c08b08050ede03483b6877b01a41de43bb80d20eea110c067044108960338224843f019c10f413980ca04e2099c065026504d60328134826f019409b413180ca04c2200c08b0801026e042809a813f021404f46d588a6107a0bec62d02f91b3e3cb878a8d9b1e843a146658f221992364c7910ebd1b163c886c48d7f1e749a245d98f3a176235ec79d0ef91aee3ce87388d731c9c38a46b78ee61d6235ac7850ef51ab63c287448d231e143ba46678f4a199a347c7250ee11a3639287628d131c943a846878ede1bb2342c77f0ed91a0e3bf87608d031dfc37346638f3e198a33fc79f0e5119f63cf86ea8c171e3c30546778f1a182a333c7870c15006634880188ccb1a3400c46638d1200622ecc6850031083e0728063041d17560338fda8ae303fc032930c8adf1474950456d8cd64aba205c093081502ce04680b2815f023405745458c5e15b2114c06f04511036049840c8823024c208422d80de08b2115c06f045508be037822e84b3024412c425d81220972285c66b0d051426335867e8a0f19ac33e45058cd61a0224ac6310929140e336850489bf19b4283449b8cda142224cc66d0a05052e036814a815b023405640ab811a02aa24bc62f0ae1124e317856e88af18c424d44498c62125a222c631092510a63188498810301ac04044138c5a1992207c62d0ccd062e047818a8313023c0c4418f811e063a1fbc66d0a1502c61fb80b084bf024412f44078c964a5a1fec05124d50dde0058e4c86b7002c72543538016391a19cc00b1c850cd60058e408663002c71e4309801638c214dc00b1c59096e0058e2884ab002c712425380163882128c00b1c31093e0058e14849b002c708424980163872118c00b1c71083ea03807283330984104419181ce4e1a0bec4df0c9a198a0bac1bf02ea266c0e94175837e019c16993fc82e747c4169916a8163004c31186170162101419840b1802619bc33580b1069a0d1c06b817528422c9c0d682af0bd6093c479817d02e61bea0bec013016219ac1a680d7068e05d459382af0bd623cc127866d02fa004c05893d9033105d60588175041e004c3368c39152a064412788f31bc2085c6eb8f7c841f05d427e86fa82eb004c05893d902ea0646009866b187a0d320bace6d049d03162948b1a8163004c337860f0c46185c33580b105f207341a48175018a508459381ad055e05349d681550cce06440ccc4fd1e09064633689bb127216d44de40c582ea185c31180b105f20644062820e82e719b4335819906a619ac0b989d526ba274a107c66f035a05349d693d6833337ac64185c91bc1064607a80130c2e188c17c8b3d0cde06449b09368832303d4046804d0cde188c30f862104e6053404081f5035604f401c80ad07120dda062c66f035a05d430b862301620be40628ef31cae10b478985470a7e10640c889a4818b19bc0d681750c2e188c05882f90cda031427e87c7032305349d640c5802607040ba80f50c2e188c05882f9039a2cf404580d9086206447908f251cb6019c14384fd06163cf479a80c508320da435f84010e4a1d020c8c1c109fa06420becc830b8a05f20c8c0130c2e188c05882f9039a2cf40ba80f50cde06b4045866d1f0e0c2c9a8814d275a260c12692ea82eb02ec058c2d10026022c337835928524cc40ba80b103325024a108b27035a0984107819083330b4405880130cd60d641a480cb01a6033ca14866f0c46187c310819904620134679808102b207d40d58115007202b41c484288463004c1ac866f035a083e0ac93ad1315066616880b100260d640058e2915ee0664005866d152a33cc11b8e248333002c71086fb0cde19b40d68e11032e26e2058c175002619ac1ac8349019e50a499885d7011619bc058940928422c9c12f81ad04c200840c8825102b24b349d686c90d9a1e743c886ab0db206649828ef283330984045820f1cae101c0cc420f811603fc0bd942307f6066606f809e8323002c70e8e2115ee389470880ff008e065c06f809902f61aac0c6c79d0da902c6009866b06b20d24a149331019e02c406b818d0b761c04107418d8cde19b477f8f2509fa057c0ac85451f2e06ac990853d136902c60058e291c5a0a1c0584175802619ac1ac834901ae50a499885d70cda3b2475e8ec10dba1a2c21e818d02ea341c1888caa831b004ca1483591d7a1a2c760866f0cda50840d68e55032e265c0bbc311130505d6045866b1d9a254414385ef1dd215cc07692cf0449004e0ba80131f81025e01382488027025c0098175017605b43118617080a0bdc25c835b03223ed40bb818d281a246a0c6c097002605d405d8191081e01ac0b686230c2e101417b84b906b6023c337866d04620ff40bb940d04a64ae40c780cb0452078c13b80af0362056c0c681991e59094e0358249806608a20c8c097081e01ac0ba84050cde0644065808104a24ee4124816484a319bc2164191812e103c0358175080a023c337866d25ca064408281b102ca03c4040824987d210a20bac013012e05b40058175281a246c12893d31c723f447988f9f00ca06dc0ac808b01d63a9407d815f1fae096c124425180260d7c04b8405001619bc30b862104a2390c7d48f391dca) (ReplayFast.packedGroup 6 0x2952683c1f103e618aa675c1e30455334e03381dd0bb1333e2c083ba999b022c21e86be998b14ec29a4cb583960622655c06d096523be47783b6931710d41e6898b077532a61e683ba994b13f42004c9f81f603fc8584c9d80ca51a264bc1bd02f250b40994c9580be00e2646c55d190719643154c81888615e41dc4c7d8bee0aa261cc1c90216052a5a6c1cb0689264607980ae9303147c05481b0928f251c4c08a110b562f424c0c5b50b4e28224a3cbe1141e16bc5e747538c92193c3a98947062e0c4c18a8981132231f44b28c391591264618983170622183430b895b15c22dc24c0c6490c9e1d4c4a38311062e0c4c18a89810c9a192c4c8852916d9264618a8313062e0c144c88c83128926461828317062630e44b48361055e25b42cf892e93032df456a8c3912e1251e3a9864f0c922d346408321063e251c4c0899118722bba640c6490c9e1d4c5a68c7d16ca26045ac4c7d860a13d40b2835d039a0d324a3cb4d0ea6193c3248321128e30e461b8984928f0c7c1908c811892251a4c0cb4d060a1d4c327864918fa0c8418f8981128e320e1ae834d0196072c0e681ab0352058428f804d015d260663e8321169a1d4c327864d0c9230e4294898098fb19342948b5497b3183460b4b4d8c9a19245a68bd906322d5463e8bd906320c74624895897b319245a68c8317b23162641c64d0a5231525eccb4f064231244bd4ae18a3219ca3a9c6490ea62b845a6864d0c1a185c5ec8b55169e0c744ac86730a3231f62948b5897b31d4c570864d0c1a185c190831912f6315433985130a32315c2918c58969b319418c8b6495c31d4c5ec864d0c920c145a68361189249bc27b8c7d055e2b84640852916ca0c7c5774c8196b20c7c5724ae195c20c7c5aa4c7d990231f42ce8c6f0a5231aa640ccd30b3a31ea63ecc9f0a5232da5a6c7530c9a19245a683211302264461b8529130930de18287a6969b0c143a9864d0c922d945aa85290f4e2d625a2c30516891d4e63e83050ea62d16277926e8ea731f41828313062e1934324875312e2258429489650f4f13d4937475397b231f418283150626045c327864d0c920d741b08c490f4e0abc6408753169a14a45a247538c92193418983150f4e0b0c3a947a795922b142948ad48ea70c943268649055e1d4c5d6859f14051d4e3198c810f4e1d4c2a98c3699032f1c2cf8a06986f14a45ef47a7974214a45cc475388ca199c3c487530f4e31345e58c37178d31f6189831706221934324895b16fa2db42948c4916e125fe4bf831d18a5313623284bf090530de2e4867897b31934324864b186e0c4c18b8bd9175225a462485291785312627a8c3c986f192c61b4c3d8a32152a61cc30506ba0d84156834d039607340d4816502c2029c27b8080986f193464d8649199614b42948ca9196630b62868546983b14542224c1b8c9e104a60bc6170ce53006948837909010eb6312929087470e8c01183ac97f301642118bf786da0e925f7c50f08da12525a4c465167f1d542404b3d88da10a259cc1451657196c25d4b21872e115a58dc6250a8a4a4402f836f07492bde1ce849295b7196c0a282f695af156494844db8cb6051426d84b495730e5c9484ab38ab600e254ac7950cbd29ae31786729497156c2ac8038943f11b424c49ef855e0d7a4f2c2af0c05275615785fe93a7079412e44ff88ce13fa4e8c0670e6a4d4c3e8935b001e087a4e5c01f0411028e28f80a301b202340d6477f83a61dfc04c49bd80b202b219dc30f067526e6604945f06da49c24dbc05b0419269e0e081c7038a45124d2d3830e5d266e1b483d3132f0ee44c5cf5700ed25e603284a90dea49fc09c4951808a019406f893902e24c943554939833a026248dc62f041923ce28c81b091e3010c1e383b911df3d5c03a48ed91da413c06e90ec91db039406f900e91b7143428b818b003e02b246ac04d015923060e4810b031122fe2798548915f02643bf81d49113038c024841d0139205e28e86729023022414492f28f9f1f3c10f417382e648aa3fcc37107491f1e2f18506843b07749db87cf04391e9618f811c8f4310dc35f479f80da073406c479d8ca614123cbc03d07b2107403a8791a7fe026a3c7c41d08b51e361ac82ba8f1707341ac82e106891a7618781bf02f1135e26b846b0d391e1e2a084588f0b0d941db478380be0e923c0c1d501361dfe9c186e28efb087c00b83b885d30bbc174862a8ef71b1435747758ad6047a3b9c3e30a8201ec3b8d39703a91d8e36293830ec51dbe20e809a8edb00f40394763823a0c7c04c4761806e08323afc54103a90066099927d00311d6601b83a68ea318b433947458a7a12840ea899b02651d0e25481388e831afc976473b8d7e4c4239cc133285a05ea398c2d106891cb62be872986ca0ee2393c0ff036a1abc35893410d0204c40e982d1069e0d1238ec0990e3a1aba1b8c37106de18aa392c0730e431f4c2b8471da71a01ca17dd3750e390bce179861d05f51c7e0338f748e2b019c99b470b80ba49ca34ac0690d291c0e0db93188e0302249fd46fd81d2513a37dc43717f11bde14193168deb10f49a446f3810a50020b8c1b702e11bbe0db94328ddb10d49c446eb810a509a373c28726ed1b7602d82088daf002c93046698c5a19a203bc06300ed01ce031807280f3018c03c407580c6))) (q (ReplayFast.packedGroup 6 0xf9c9264f439e1a32ac036806b209a429c29e902b0942234a7a0c1e10e3d3cc61439372843b08d410e4f2d868a424a789cf13214d3ca6015801b0c6218bc1d4425784ae0a6a792c0b10671226e189889a9e4300ac00d8a6b07513c761e290869e3308d48ed4f13878a4282788c2d3247d3c361f283e724a139f673e87949e131ccc9a9927d26b600340994801842e2002782c3c5213d3c062ab85448f9b189430c84b68b1f212c19087cc8b17163c30c858a9dff06dc8574efb87a644ca1e3c3c724693bde1e992389de70f94844477b833a1dea777ceef2312066c8754eef833a065486d4eeda64a04c276ec4270ce53b66054842e9dab034c013925d03153b4609581609d9b143c3394ec99d8a405c801819720293b167629009033640ca762c19d032a401a3bdc09b0ef6047a760ce9d21113ae603583cb2111265e00b8007132d3ac6036806b079640aa47dc7ef0b4a23ea756c64908253aa620a83aa9d4b010c03a83850cfe1a82750c2af06c12166416831310e91f9642c87e49d3b0f341ec9232934b269404d4e998c9e0c0420948f186ca23c274ac32505f92166464821710b13a3633f83829d0f0d2c741c649252d39f63aa8486902701bc1e9823d2401202618988788fe71fcc40481f903fa204a73cc5130ce520fe4458313107d21be189886e9ce7473411e905e9cdf08e411a91d29cdb01bc734c5570b193996037806d067e0bca731c6a50e660f34a3346958d2a087a72fc6250c5207d272bc5130361391e1b283c3076d390e2118e3186da102a714c0fd033605ea708c6550a1137ae0f6822882ff13f40bf4de1837a03fc09c4dd986ea18aa112c28704491ce60de80ff032a1ce26e0c0f10101360618c8b6096970c645a54843888e0dd420647678d6a1d9a3f9cd810fe607e44214d8183fe07ec3eb4bf78bbe249e3288506920b196c31548f98a32151a474c655067e1412472c4730975235e0d681ab00aa02ba45bc557252121de2a2929100be2fda435c65b0961209605482788cd30e341cd8038887f007c21f40b380b202ca0b9c2d70d7206bc0b98669082620943f88867922e167c40148258ffe244c2d189248cd305cc16b86b9035e19a43ff89130b461694492888d116d19a60b986690fe316d42cd87fa8cd305cc0d7882510061fec32686490b3a1fa440387e30cd214a43f84825835e16dc2cf8917111a22d20b9c87705ae1ae40d780a301a2033c412864b0ca20d340b988d710d624ac19788671241235e06885b50fb6201c19787fd10cf17ac2e2923082e700bc11480d101260244433892702e60cbc904891f0bd616ec918482590ee0b5c35c882510ee235c2da83130fb1235e0d784131bc221de16b86b9113206bc3ef85b70b6a21dc44f888d89ee49ba406c4ef081d1f3e3e7807685af0b5c72b880c8adb19442b6488191a2235c29288e49093192c209483d907a23a429488f8907b148c2968904906700bc114481f8126023c30d83f685af0c5416b480b8a2e391a305c60b0d6e12023dec6b70c151ede28f842c8f37138425a41f7a24e44640cb90bc835f390c05183051c82397c0fb81af05af0c4c40541af903e06bc046801d012200bc106827a835f1e6c017822906b20234047862f0ce606bc0d487bd0f6d06be08b8dc10c7637ac0d785131066384416b48338cbe1e543aa831310664a7441e4825862621223dece1910820c3c714479b811a024413c444589ca111235cc08d01220abc13c41f781460c1472088551cbe20340fb8d810f7907de6f58e31111a07dc6ec8117104a0af416786b90f3622043ef4e5f862a395a0d7c08d011e147409381ae9caf0c7c412488188e212f426384cd0b46220443d889308d6393632b84b69c9744840cb90b49c5302340478e291081391e049808d085938660488e191c8e065c0cd91249c8f38640468091217206548724e43819e024c335834d0025136626c864d252d38d6049808f0a1e38d2720cde1113d38f618a881a9c73154412583fb0b7d38d6236849a9c630234048827a9c5b00bc1044e299c420b4c8859141033a4332712c5ab10053886046808f230244540ce90d29c3b246c13d4e19811a024404790d52306067488b4e1584f2031c15d499b8876266a6f3c27b1bbb0074017820c9ae3024c047847307ed347e2d785a70ffd2106046808f1a3e21020f7c63b03dd347e68f9129033643a2420cd71230d0b5e189884083df0b5c32f81ef0f35028e0518ddd1b830c5c3dbc3130f6d211e049808f08e6126a417c03d00ea4ffc37540a39bce00b40678dc102964a7c6ee80d1004a023404780a31bd606b4289882e903f0c4c40f482f862620cc4178841107a133442380930122023c1fd9213061a4682708c4cd062620ca6f5c08d011e14640d64de79bce37726f4c3111159379e01680cf1b82052c046808f0352053c6ea8de18626213a6eec02d019e052c6c087bd1b8237740a78de11baa227a6f0cd810f7a00b40678ddd022e052c94f887b10aa0234047863b035a144c28c8887111a119c26692aa9bbb36043de8dd9811a023c0d44dd790e60c644124dd58c9a103a6e0c08d011e05440d44dbb823220926d7c19d032a43726d6c64d09c6103a6c0c321104935c688d819d21b1347e0ca8197217d34560cd90ee9a1307ac11547d38fa604c2534c059015d0df653d8a6906fa) (q (ReplayFast.packedGroup 6 0x1dce074877281ab037c06a4e6381d2398a63ec0ef18f93e1e07281d4998b10dc662498b81d2262a4bcc1c512f10cee144833a91f703f447d4f63808e3d8a331c0670cc53c161e98f049e8b0f4c7a2417f838205fa667c443199d1dbe071876e992f03fc64b4939808a24e23cbc0e30f2d1c0614487008df703b437d46f781d61bda37ac0690de91bce01e86f2888b1454222473188661cc2794c0451e513b6628f8ed89f070734a31417180ca05c2375c0dd0dd53e06079931e9efb19b40c7803525be035ca2f81cb00253da60358f69066937060268dc09b5b0c146d6487186320c4c4384e11867e38427bdc4e109653de6019801f0419265e4cb82209ed7189c2c64f438c520be2786c05127653b5622385e88d2b265c34a422583c2089275cc65308e612c24cac05b025525fe4bf8311062e265268ac32106462b4a3d6c7ad1a2a462a758c515092918fe32186390c7e381a463c5a9118d356e5298d610b86359a529c5c90b8a356a496c6590aae161a473c8e70b3616d452f48e794ca167c6af48d591aa42b246dc0f5057523561e98f0c91a7231c6ab85b514b9231e2db85b3154d23161c0837f14a51c7601e871c8f5f03c446a47ab8c560dc43c0c55f00711dd65e8831319811cc61b3841708011c7606e871c8d831b04398894503fa254a398c1f903f6259a360c92d127a07fc4974661850603bc2fc92648843108446384c71189108626684c311a5086628f81b080c301b4030806b0e623ac4817417586b2180a06ac0450f0101867a188e70f5605d439888db01aa0f2c07d83bf00de01ac030802b003610840428045215641bc828843b06d206dc0ce80df0cc210541d2847f09d213bc08f87af0d824c942ec821902e11986022808501f606dc06f87751e5110861df806b202219847b58ed481ab006c1df88db0056108406a8f43074a1234a308f788843236c01580d528c210847bc47758d5e4e0c9a08eb90266030c1d887749ef30efc76a88da9eeb06dc0758c9c9ee708242494f6b81a64e9c0094eb98d963ae4a0b4f1185a22d323d7c0fb193a1afc24e86c10f5d3ae61d9813291b71cc47b94813808a06743bfc0df0efd1ebe08f847f09f11eb60ce819521bd1eae03587311d7242323bac045010a03ec0db8f2901be1abc35593410cca1afc10c81308cc300ac00d84270cc11cc61e981748e4f0714368c4a902651136246867288970c6c152435187be0f94925419188fe0e920bac44b02ea0f948df41758e6205d422588e700de01b4368920122ee48740c8823905021eb43d741758da205d4398844b11ce01bc0369239240245dc07d8351069e0d6478893cc86a3045c036917701f6039401f83bf019200ac00d82b513020f7c409924b00e60e94350847f0ee905d6398844b11ce039408b806f00da01ac3d5816111b61b449009177233a0d441a7835902ea48fa1a8c06d22ee01bc900803f01a601841a8869f0f5e4c94146844d02e10d46036917700de480407280d301924edc8ee82b504e650241309103241e02641a88727247d236e01380d303111ebe0db80fb01ca018434f86a5264a1afc34086ef0a4e0752398c8e701a6009c0c981950da206248ce46d187ca112a330c48d07491136398923e889701ac4738661209a112c852853900d601b481581b701f604cc9a086e51c7e0cd406980c901da07540c9819d032a403482088db0ce5112e035806d2056239c330904d036e03ec09993410dca4294076853f03aa064c0ce900d01da01ac036902b036e03ec09986d10e1a49f4037906b0192018400d80ab089641ec7b5826f08aa113484087af0502173a225c0ed00d601b481581b701f604cc9a086e500de41ac069802701120a1c64e844b03aa06240ca90409ed7032400d80ab04c201bc035906b1ed609bc82e908104660a0407582a49e5306747944f6b8192006c13880aa8cc702240f086629e53037c04d4f1d8cb60bf2330c06b214a19841f090a691f701140cd811e8fdf1b1436c46618cc213a4330806b1c7e0cd492d87ee8f0306743c047ef877e00ac00d83a51ee51dee02280df0ef50eb628d839d075a10a2330c06b211201b481584a1214e41341df802b0036429429f87ef0cc213bc7b983a91cda23ea3f7c06b214a413429f88ff0b721fba473c06b1e86239c7948f1d1ed6057480e4f6b80d60f147b54f1d9e52239c0358f1c9ee701ac7b6cf0521360f5c8524f6b82ba406a78ecf1d21113d9e1408f669e0b0f2c7824f6981aa034c036806b0056009c31086170cda0944a3092b9097612a411188ce9ecf0a1c83a47718ee201ca794c3df1e513d8e135809c9e530f4c4738f432466057489b48e791ce3d0c0ae8f631e520f4c035901e9ec70f2c794cf29227201ac1f2901c9e53239c0ae8f429e4301b4312861909753bee05d867291cf3d0c03588e7091e3bec80c48e7877e239c03580bb1e413b56794867291cf01ac05d83bf1e523d0c015801b091a0e9428b851108423b547b38f63247248dc8cc84fd11ce14fc8db4f6780d602ec015801b091a0e9479485111daa108428b908d211640ec27e88e70a7e412a7b1c3bf0056006c7a1848d074a147c01383cd025644d27afc6390cbd3d2e34d84809e8715247a58f429eb7039c11c82810d7e327434f800500e53d4e1ad86729e9701ac1e990ac9e8f0c843e24f4587be) (ReplayFast.packedGroup 6 0xb2c1b84b7b96f60c641888b6296f740445bd531d86262e82632cc6516f94c6e1948874a63314643a84107820e04243155317a03a16d497953138a3a06c2976d2ed23ca08f483f5311a56e06a2987c64f257d4c362898498a6170c648e68c588fbb0c4c3ee489186262242445c88b0a5221f2413c8210622209a982c31319712dbe5b8852516dd4c0e1a482f2a60311ec2814dcb8c6e372a97dc31319a14bde1898a3ca5e70c4c51352ed8476091483249f18b5e27c26e8c6350c723742975c26b0e394ba6065834aa5cf2f842d48b8ea5cb15442de52e38b5a16bc2d38a62a5c30fec6b94db188ce11946d852d988ce119467d47a98f5219e254bc5b1152d4b569c1809ea4b3192c872446988ce11a46c847678ece4962968c4c71b154b3e9498360a59b17e496247818cae18ac2aec55d0f011eae32b87aaa593119488d4b15898e133458a49f58b5e284c18f89f48c830af432086cea58f4f8422c514588ce446a50ec5af143944de2ca85af1539446e31d911a9a4b0e041bf8d24a22f07fc89b4af995f2445a4f3c1fd13cd43b659b831f17a52e8e5d1831f22892e8e8768ad4818b031418f8ba2a587192c95fc3030825031629280c4892b049c2778494a39b14948e64dd9829e06aa5bbc4471bb2517a5b5cb890632337a57ecafd16ed2bce5798b6a95e32bc418f8b68a57b0ff42a252b9a5224ad602f8208a55f13dc7415257a4ae197a955c4750c554a861828eaca51f13dc8ee50e98b8243a2943c66925214a1602f92bf07494a061bd928ea4e7178c2fe526d8aae124a20fc46707f6132c1bd844f0902107c356c6ad0ead3c760a28f1ca4d7008401b83a4a4cb05142624c838c5e155c6415119a4ca16842d18a5495ff2bfc88c52659a5e16e453e4c439886132c6095127857a18ec16a4d2b9a5633c27a5cf4b0cbd367e5c78bd70b4a28425afcb5f171e2f242658b9e96bf367c5af84d11701367e5c384cf173134ae2688cd89847308c2678c0c9a53168c89349859b820582262cd2b130a34a42624d2b9a5649ac9324d2b9b12367c2648d2aa4d7130c2678d36a4cb35342608dbe898b36442628d32a4c318d431d8637189549462778e82a2170fec885524d958a0c6c5b6523797462efc2918bb0974714a42928ba2a46748cc2d985b513f948ce50785b9171948c62da85a317a946ee29e853b237548268de853f24911b0e08f86c303a948061ce836d08194776182926e88af147409384ed08ad474e09381b0a39b14a467d51b78c36122494b5199a4f2082257cc31f06322be28a9d153095247728c4c36d08212bf618c8afc93d307fc0fe89e8a23344645bd518783fe07f44f951838a5a14946df516b8b5a29024f3c1ff13cd345668a896ea1bf0c8486f514583f6284a8a0c1f9153544de0fd8a06a26713b424a51298cb21eaa7b9cc090822111c4ea837496ef2ddc567495b88ca36ca4a4c94912b527860ff81fd13c1256e7b9895a92930c64190894892a70c844a94b31863e2cc2893cb7506362b32892d0d918112bfe18c8afea22f445c5b8511b857a1e2454a4aff863e2bfa88cc31b15a5445e18d8ac8a2172dbc18d8ac69603442c18c831f1601442e56a831b16f943be28b8542a1db07f44fa4fe98c963fa24b3c32312cd2ace24b8545073e2aca875cb670b7227ea5bbc31b16ed43a6324850692930c7c4a4495b928a0c6c4ad50e589e24a5a86fc31f12a937661b98dd8a1bb3c042c5892d1615436e26184cd1b6d0dd601b802306e9436606690d89ee70c747b94af3863e2bca4a9c31f12a52bf618f8afca1b30ad46b14f7386462afa1bac37506da3dca86ac5c10bf9433618c8998a15b195428250ab889e107a853c3eb00a60fca850c4c3135d1eee19083130f751ed63da8317104541d62dc85a115453e2e7c58321283d417e18b895ca09f169c2d68b8ca09723547c7cf8f06320c4c627503380c222f2452c061114940761898c60a03700cc12f501986222d7280bcb5906222dc2648c3131921405618c831318b140461898c6298cb0c4c632500f86320c4c62b4cb1862632c2804cb5706222dba67ac31919e93b661ca8ed8a00305147bd4fff8a3e1d4233cc641065a19e24b1c31712c51dde35b877683e707cc0f285449ffb25a418e8b749ff313742584ff3872a22da7f7c1c90216062a7efc4470bd53f067ef8fc09fc7155c7f14fe9860a104a7f1c64b0b0d3f7e190831913393f6e2e285d31ab93f6627b83ea9faf14942948d869a53131c2688d289fa711dc3154765827e12ea27fc46709fe1d942404fd185da05827e7c477029305245954fcd89ee4a5a7e5c0230419358e22385fe96a72d4c189831918a52d4e5a9831116d534761888b6492d734744b54a5394a6358a7e0c971063a2df27dec39507dd3ece3678778905b01844164f919f4a3e427d8c16507d205827d6c31319413ea65b0831712d934f6082812a930b132c26684bf1a7925964b28321062626124b2cb59062e25927cbc53b1f2d1f0e3e18321106134761908d1c9f4b0c64190831312f53e7e5ad831712cd3e467cc8f909f3b133425f8bae9f330c7418889589f2f14fc79f4f93860e3f1a5afc4cb099a2e3a4b5cb5f062e25aa7c8c95b062e2d3a7c7cb6706222d427c5c95d062e2d427c4cf690ce51dc60728770915f037c457474583761d12408c1bf1021)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c045b886cd06262da48558b669603314462c90ab189d1eae32b8fd2853f0a7c36e8afe8e77024c637429f8dba0a7c580437580264b6c0d6429f853e1b745fc817513da3c047c089d3085a3c047c088b7073e08240f1802f005210540f389cb0aae17c431783750b1619b483f85c119061eac92b830709f2071c90691f52476486487f923d01120a2403384350796038439d49ed93da1b7418d8c5e93db27b49ae935e86eb0dd46b1945e920b19b4482534b8dba2c02482cb191209095e184801304ae095299bd33715b94cce18c8abca65f0c4c62a5301818e0ad2825c4f9209543ae18c831106362af283fc61b0b190a7e14f8bf9265d317e8758c5e853f1b7483f876f17f205d414f842ca57316e42d08ab0a0ff1b7496e876f20fe004c5fc8a6a830b0614980490588e62412942c67327da06b283fc37508193e0645b92851e012fe65fc86029a97446426684cf1a96168c52d4aef86360c445774bf98dba147c28e8bf90bfa2c9c94288b697f33c0436e85fd164f41fc15a476f819a0ad236ec1750c5e1dbc28c8ae1035a06c436e93ab13dd1dbe0ba8bf90ede0abc2eb8279040a097a3b7c51d0db90a7e1ba945e84cf2c9c14f826705350126024876e8dbb18bc339861f1bb21b742494bf982ea18bc5fc8f810ce61b7415792fe8dbb06b40d88d970db9079e31381e725713e064f28f80a5c3072c95b4f818a3e2fe47c08125041200dc2ad83a525213e06289851f17f205d40d489cb256e032c06b832b0392058c27c8b1b0bfa17bc32b84ba939700cc4e54db39b664b846e64f7380be4a425fcc1750c5e2fe4339861f092637667b481ad0362023c6cb8105275601740098c6f86da00e2632cc6518de133c6454c65899a4d2a572c31f15c92fe60ba85fd1e02147c2898545092e156494583a50bde035c02e931095ef2ef41898cae91ef04cc00686be8cc703ec09945d7855e09f20ebc0e503a505d647b862f03ae1474339866d0c3e05d457b8f7311ee18bc28e86730026187c249805915ee175c7508f81015d175e47b862f0a3a19cc6e083390116004c12a8f01069e17c41ac83092652095c130827717f234246cb93b504b64cc42eb82812666253a0bac8f70c5e075c28e86731b8202ec0ba862f0a3a19cca0e829b011219b42f8823100260a247b9833506a610541ce8069086a0cc41e081c701821cea0ebc8f70cc6075c28f849700b24caa5fcc2af04be09da0ebc34f1b82064c31786730c3e02ec12a849317f2004c1ac830904a64ca46ec81ab0492053c0da825101fe319429c81d70dc64c1c111817a84af2c9c12b4c658c2e18840ae8c649bb32fe400992db1b2e4a2c054825d04ad198e47b8dc10c5e198c28c8ae11bb2187c948466380ae23dc6e086631bb2147c1d28037260b27941044dd997f218bc33980bb02ea004a331cdc10c5e198c0d381a50ce602ec30b862102ba3764632c35b096a1312331c8b711ee3704331851f13ca3192383d3051791198ea0e8057069e17c431786730cda0cc405d829b049e012c9b7820904c202a41578f730612004c19c827f280a0d9c12d81ab26524b6c15380f90cc61c1a9b7c1ab1b2f00dc019866d256e4b6c06b8d1da8c2004a632c0571b2e02ba611cc6506323472605cc2309a2302a9b6c121267d4da617a815705f94d9e3368ae0a6c708ac98f5361834a05aa391c0fd0d3a1c8c19d532f8cda29aa790c62f18a5317e62e85a1189d315e0c081aa91ef315c02b8c5f11ee08242ad92909b2f03cc59d4c5fa65e315a3b2c6190c4a1d94790803898af23dc24b4c538cda39e24adc47b0a264c34281840d030a49ea234c46912b6365a606c1830a052dc61898b7096df2dbc1898c53189e316462b8c5f083e3142605cc0b181a1334609535f93da278a9aec5a316114d6632c8b190c554d561948be8a6a332e42948ca0a1d70c4c8754d61807e01d2533cd610b46299a99ad46115c13a265128a3f064e2942737d3351d12285a119c23320b239bc8e4534f862a32e29a6c46d26194d2e2688c68a6932e641898c8aa68f043c3154a99a7e62a6259dd07f0bfd27b659d85b913d93bce1e58ef291ef23dc30180f305694d1632d8fd293db16844f64b3b967616944f94b03960a1334581533786262afa58cc2c7266d132e5868b2f09962c62572c31315c94d0e9588672a67f4cec183533d802619ca99dc13d02c541fe06685ee846708cc83f53398cb6310c2585337859200e299ac32d065e289a47bc8f7265f09cc30152b1a562004a92bc63524ad3d6e0338f5aa65b3c943394fd78a5236ca6cacfd71b294cae1d285590a8923de02c80a911ed08ce11f823320c923de31785450c3e156447b49038c5e17bc12f80d7088e00dc1a4801311ef205c1d2486f920623dc29188e2904f209c18c886ea64f0604991c12103514c860d48163039204f495b52f38cb611dc164862a9adb35b4188831913f135b697989fa9a4731e41898b8e972316844fe4abb97222aec6b685a51c0d2e466918319172216e45094e7d8cbe39f488c4cdd99ba0c645af4c9199222e7a98fc65b254d4c7698e8c929a5702a43db4d0d828a0bca67bd08f0e3a43fa621cb3909f12fb6194832d17d9309e6218c2699bb33746738cf70996343266ecd2b099e133466e4d239a4634642d08ce89b2b36242968d94a0ff4794737907ea023) (ReplayFast.packedGroup 6 0x7be416812f10020afc0f7885b0cb2236417f806f00da45a42be9154866f0c4c44541ef91c60af419b81ef065e222a19bc86f097a10845f781271e8d0afe097882d0ca20afc16cc8d90b461f9a15fc6550ca219d4400883f025e18cc263852b0a46149c15f886111d60af47af81ef0f261c5c16c833708ca20144644337869e0a343ad8061095a199c1b583b90e66511c1898336857f20fc09784c7100218cc252865f0f261c5c3ad84ad057e0af416c857f22350afe31984c70cbe1e4c3ad84ad057e15d433342bf8caa0afc42944a5907e148c32a865100de01b423284a522b21fac40287e48fd701b403791590caa217410b87ea900b18347a24801900204bc32888450b461f5a400c83f105a200441a412f905a20fc097884b106a1924400c52910a104be45c882d100a21b4458865510d2194448a88df11fe232c1a7806f00da2004901915909f204bc1df91ef023701ac037906b02ba44c48d681190236246607281d3117b4e5c03a48b9900a21b441688df116219544348651122a232c31984a9117215d415e84650f121c6416c48b98ca2245432a880110d122c6416886d125220fa436c82d10da20fa437c83f10de14a429288ce90db1924947806111612016416883f00de01b403088b90c92193c325886d116213ac7a98529117a246440282171e12456a7a9c60d11c614944678f458a1e3e2245ec06f0a5212a42508919100a085c90148b1916214a445e48b980c222e478ec4ed10e924a6494852911bd21b642d852910d920b64168caa90eb01ac1f9482d90ea1384416487580c20c4c27088749e27194c03688e49e13127c8ac4b49a54a2d243ca4efb8cb20dd431382fc9d634e3403a4e7d872e22da47fc49d0842232c25f88fe9a0f341c12f4c7d850a31f219dc1bf0675125628e84949cdb19ac5354e6386323e626e5c0e11ec524e606f8938830b144c0c2469380ca1a4a6cfc0651e11358e0db86629a730f64021807491df398c1e6927d0dde005400288ee9a5701449514cf789c20fca156c2ad01b133761aa9240984f01741d24c1d89d23ac2605c5e301b12fe61a080d8970b13a42a54b6f80b201740d44b419e8a3c4a578cb1926892b5e07880ae957715641c8929092074cac24b47658c4e186417b47078b0a18aa1bac6590b1907c66058c2682eb05d41ba81f08dbb10440094375824e4c4a14fc55b040a15120f9c1f304bd07c614f817503e23c041028c6503e222dc1ba838f0a3e0a7c36e81750f6e3c041fe862f01263bec7808205040e0c1c32c8e6d00724c9c9f78e9086eb07c42ab8877116e0a7c7808207074a00ac0188b1b2516081436e81750c5e1d9412f827907fa3bec1ba87068ecb07c42ab88b7053e3c0410383a5005600c458d928b040a1b740ba862f0cde146463283fd0e0e1d94585912905d6310c0b447658b1a195c8254707860e196489482dd0b191b362be8a5e86df460c7eb870683e307c46cf83130d9907c614f81f106de34ac3008d630bdd07c61b7851f02ea10bc14f817506de1d940f8851f0c5e2bc41fe851f09f213147a948f398da22961898b848ecb147c3178bf91bb219ca0f8c36f053e05d40f8820518ca05d436e836f03e218bc67583fd0a3e3bec60e862919ed07c628f829f0dba05d4317827b04fa2fe468482b1073e020457f81f1183a3bea1b7c1750c5e0dbc3b28ae111e606b4942866d02424b84423c0d71812004a3b2c175053e0dbc66e8765040a18bc27c84c5108e09e41fe8f52908f5024632476586de4f3c0ba86dd053e0dbc66e8205040e09840c989032522189c30c85590eca09e41fe8ceb183a4a9c1a38ad71576211c4ad803920662294030931a95772aec5a08b6e983b0c1c60e81ac8ecb02443b249038dba05d414f836f19ba081c317856910ee240c13c83fd19d64cb267bc3070cb6051425b815d0361240ea0489030c010dbe14f826102ea064c28c836f1a7213e426290ff19ba081463283fd211e33dc2dc86f29a730dbc36e85190a260a7c1308175032634e41028abb16de31941fe8ceb16364ce41a38b4115ad34e614f817519bb2bfc62fc55b0a892d0618c8311065a2d0256bd0f923d6421411e871c86df0dbc56b829f02ea0dbc5fc8205040e1b7428c8c5f09f231941fe936d24f631be2f785fc98cb097c13c4c5f8dba05d414f836f17f20c1c62f929093db27b45af4c5f8c4a189c435815d19d606a460ed3f51e392fe613d84930ab6097a5b8c65b25550dbe36e8abb06f21b7418385190a260a7c0ba863516e200dc1b78aff0c060ff499c84f9098a4c8408b8e7c96e30a7c0ba8b708c7f18fc6e54b71874a00841038aff84be09ea579c20903c64c7a4f6c31318c90a7e36e8aff13da0a7c25e8bf902ea18bc5798ae11bb2188460e4b698b463382579c29f0dba43ac5794b0186222af2579cf8f099e2bca57ec5a31a7127b636e829f17f205d48e98cdc853f27b445b862f053e2fe40ba8af19bb22b824f6c62f053e1b740ba89ed24e249dc1c790d9266927b6317829f26ce27b2133c30904ce09324f6c6dd224a2fe436e862f26862bc42ff46cd999231e42d28a3c853f4d2c14f86dd13da22dc1bc839d15fa4d3457f86cd06364ccc1898ac90a4a2b1a366d2a50f2a1b3499b49ed8dba27b457f4afda1b24802578d2dd26791b363668afd15e20c7c88546cd8d9a)) (q (ReplayFast.packedGroup 6 0x38d427384d911011bd60478093208603fc399927d0e4d176e2b9808d011e1bd439793070bb61f8c803830f01fe05fa2edc6f50e661a1493e84a90882070c048808f207203fc27e8de10bb60cbc29b47e38ae61bd49a98441038601a4041808f05120cdc9ad80e320891f6e2b98093011e425481e9027066f06f407f84a9066e1bd238fc01d005e0834048808f065222a441587e103fa1c7a3c6c84f121a0074048802f011e227c401820d03fa416c38fd035061e4152180c6f10e3e15b43c68ead06023ab4741856d0ca2031c15d801d005e08340468031011e3f340ae84ef075206a4782857f1c321f023c6c8a112191c7e38f8ead1242024c048907721161e342dd90908f1b1c7c049908b011e40ec756890d0bbe24942d488bb0fb613f447a471f8de21f8c38f8301860206ba2edc091011e40e481286f50bb605fa38fc0910e3e1e340479039101e15cc16882e1204a03fc4bc478d818e0074017878d0b16177c15d820d0aff02340488275103215fc2d58909102a092c447457f8ffa15fc12587de9033206448f824b1131203e06783448f1b00bc407471f805e23344078091012641f404790430ae6031c041906d0b160a1c0f085df0382110438f823b0f1a420a466c093011a23b23f1c90d0fc6177c450ce2512491f6e049808f0fb6137a3f1c02f101e162a3edc031003a38d428887d587560fba378c093011e428c82087db0de224343f18921114223d471a85110faa2332461c0cf25651f8e0479041012641fa3eac8c32152423a378c64b0826023400e8091005e1bc474c820d20ba09ec046900d012241ec13493010faa090484046f18ae606bc017822920d600747eb809120f608dc3f186f11e611f8e048907b03c2023c820808d201a033c13487011e591f6e80890ab20963f8c2cc8597019e00b4017822b0fc641ac0be830302961f6c81582d3212613dc9478e869fc700740178fe30fe942ae4868599100542a6018801d11860eac1fd8e3511e937ee018801d10160fcc6fd83eea11f0e0484d507f89be228447a504b9d5a104c068802f0c9e17bc1169033a15215ec83550118ff600740178fe3845641ac11b8fd7841a41727e9c0d11d06101c2f74fad812241ec04990a3215216ec4908fe312213e6628e8e6c9ea718bc7a94f8989623bac6b18f3e8dd74ffc3754b95972a2e7a7c3c091011a09e416b4f818d720b5a5cac38117293d7e31686311ebe2e5a7b1c0e901ce3eaa110c1dd046a08826d2cda503fa29fa7afcf9d17492cb65038bc103f62b223b0c05f0ec20ea24f4c9e922822cb27abd31515093d4e139820a9e8f039403a4f458c5e18c46cc8a7903fa2e62784cf570a553b3625e8f970a7a3cea4e4c423075526ae317862d135627224d2c0e30a5610644d24ded81d234e24e0c415087d237e21088de935718bc31889ab099a27026c5c6710a8512c625e86710c5a12c46c58ded151613342a18a849bdb36443168fad175d364625e86710c5e13342d785431b6d362e31686311b163642664c6711bd92f5e5eb8313199112c6309860d097a12c26c5c62f0c62362c2d78a769c8f18c44d78ba502323622700c65905f9205e31888169bfb041c01c475980421d62578caf1007137ee1d584e5074d095e13b8256936f078c4db4dbb8c6219b476646c381f606dc3614d198a1a14640c54ad7809a2b5a4aecd1d06da004a26dc46b09b524a668c892912b9368e33881aa9a3306744ae4c4d833a06548694c078afa005a5e8cd1918ba0cbc6034b4983c60bb41144aeb8946358a4f9c5050bcd139e273929693b327648ff8579240927662be857b249d270e4e190c292e725cc85b487b9b7621ea4e8d0c9223e065c89649c3a256065c88e4973a22a065c891495da1ce065486b492983364612475c92911d62a9c55b8593155d07fe5538a1103fe27ca49dc1f903f62f42494c92912762a942cd8aa2927716542d38aac9253168c2d785b51bf52456028919891d723ac700859f1bf923ae2cc85ab1c09238e2d88e00906720cc06c48918082224246cc24500f5232e0208074919308bc11582e503d922f617f81ae917303fc09948b1a83e2572450c4fd2145224611f807291171a040ec48838946134a437c36908760ee2436c03d00e921a645e81d890bb007c42e486186262baa42ec035074d214601b803520212116028929104191d7e076875e905b3de40a54805a3764822400c9731276085c4e147eb83d608a23f3cdf11b4613346fe401793a20ee400880170e3d1f964ec85ec8f0f0f243c347b9828a05a234dd28d0d363d7a3adc43308b51d0e33686d58a261d42356c4bf0daa1ab4946466789862d22319c063257515fe048808d04ea1f522bac4411c8d14ae21d8369076d149e29e81bb1f0d12960e2874286d7226c42543378e6649f409942d980da01ac0b142bf857e0dac42842bf907e14a419b883483df0624281411b8236209a097c31306421ee208dc801107e04bc41681ef057e0b6432888910c661954263865f0f2a12a40e2811b094a201440444a586261292256c51d024e44ca08dc755098e313408d831310a5046e030834f00de12b43ee82170236480a256c11700da01ac0b042d98ca20b62252c87d0a46220a19bc31310f90afe400882d057e0cdc47142bf907e14a41b5880083df200441f82bf03de14a41b5c3131141) (q (ReplayFast.packedGroup 6 0xc44189882a803b3e0400e40d18a320aaa00ec01d066e0b5c2dd864d0aae034434b892d11d217aa34bc02f045203442c6858b0ca217aa326c01d0fe21ffc2d189128b77031c0468091057609e2273c4ed09cd15fe23284c3090514de3d689d089cf0e5c1f543518a2a13945904337866e1fd42da890a866f347c00e4301812602341ca842a85f70a2434942698c963f320cdc61d0c4e161a012c3d306a1007600e8e41261e0092051ce4b2225020e870917f03364482012c2fb004a1f8418c87d8804b0c0417d823d01063a0c0678345004a03440638833011a023c277815d0352028c73187be814702340478269108238844b9830f10f5020e122823d004a033c06880c710660bec049802f011e020c1fb84df1b3a11cc28685ef01460cdc8f4857923cd0cde06380d118de0aea051c91d11ba14a447e408385f6009406780d1018e20cc11e834b012602440478083231a478c8f084fd110e229c193885e81070bec01280cf01a2031c419823d0146023c1a589a700c6024c0468083066e46548c990d32286464421e83d301ba12a414486970a550cde05182fb019e0d2c11e802501a2031c41980930b7647ec8ab91f909fa12a41e988b302fa2342180c025019e03440638833012600b40478ead1092104c326881f029617bc180823d22aa47c48c791ef23ee15e419b4301900e1fb429687e885f73a640b94275847a091412191c684d30234048808f231a43c40cb91a8803b00749878e40817b066c871401d817a007406880cf004a031c4198e690b16192c32882fb0bd500760b980bd1f0e0074068857f04d2192418085ef04ea3eb2134c08d011e4a5c2098fcd02ba06a47648268803b139c06880c7003a020429b82bb0afe4abc637457f909e0c6445645378d724a3c433892489cf031c15c8f8105690ef677789c284eb03442f7802f045a40cc2be84e684d31ec43e585a50f8102f605e827504d10cee30e8f6a85f7227c7c08de884eb031c00e8275010213dc7e985fc853342d42b290c084eb031c046801d005e023c04084f7251e0aec13a864b24de05640d4820d0afe38643e587c90b321ec213ac0c7003a3f340404269921a200c2d589251242200c486808d0122227c13488ad1bba0bec13a881b053207ec12591ce85f7031c046802f15fe0ad2134c89f0d7238f20d7ce8302be3ab205ec537035e02f437886f5215615f433a82d1011a0074048802f011e3ab4115820d20a6418481b900b03be09a41de906706760bec38043bd8cea0b841de90228deb245c4498e990df114de0d780bd019e14dc48b891d11263a641a488ab06520074017822b0ff60834833823720b514de0d780bd0de215f429b85991006033c0178e99069208ac40387df0e3e419a29bc0cf005e2434487888f1d320d2445483290456419a0d7c0bd0de20c0429b84e70afa245c2be8413035e1bd237cc31111551bd645583111125139e017822d01a2033c048808f20c240dc27385ed069a419c7c085bb861e21cc42a832d1145139e017822d012641b404884e720e615e448845378a6e15f448389171d0615f427b88b50b621fea29bc02f045a14dc05190228a6f00bc1168675077b023c81b81bd012641b41b4843b0062007425484fd0a6e1dac3b4935328f20edc20083bf078a10541d39068860300bc11680cf005a0c043248653122e052c470857d0952408a180c02f045a033c1a6830110ca244449188970afa0cbc8334301814600bc11680d1012217bc18083bd09ce15f4431891d065e224a273d0610b7641ca1ded0790b764262180c02f045a024c84a902d20da27641698862817b033c18080bd077a19641a643bd877a04b405e83010de2033c273862509760d3437a8e9906911bd625488e089cf163405e83011186104c18084e7121a24ac47a88030b6222ec6fd85251201139e05e83010126023c27383f70c361894239858d1186104c49588e10a522402273c093011e143424d861b0c4a16344618dfb0826243440185b111750ef605e83010126024404783bd207241f481284fd0de90ef62738301017a033c1de834d01260b8484543bd860202f437a86f1019e00b41de83fb0df2052c32c82e10826248237cc7350deb033c1a68093011e196417082ed06ea18941fb841311e90ef63788369087602f41808573019e00b437a86f908021cf49a9939d077a0ee424e83c502960b44176822520d11be61b4843b0ae6033c016808f0e6a052c39f86f90e6e0ee41e284fd207d1cd61b4843b0ae6033c047849d0e6a0ef237ac6f106d210ec05e83010ae6033c04786f50f1a0efc39a83b88f1b13ec05e83010ae61bc40678031003a023c1d3878d0e6b1cd43e8873f06991e361b4843b0ae60ef4405883c8e7f0b44176822509fa40da37ac3690876033c018802d003a100439e9353273a0ef41dc849d077e0f3c0a583a905a20bb471a822520e213bc47a44e78ae61bc4049808d006200740479021200a40b427e844103820da427384010e7a1cfc9a986db077a0ee4714849f077e0f1480990312052123c1d444e7812640b40469005083240ba05ec3010ae61bc4049808d01060244047878d2586028c3ed89a709ce4014812902d051211041b4902f00d2038c05e45dba6a60ee2273d2c301461f6c3258573012600c400e84410952176c37a83bd07760d941df909d0752) (ReplayFast.packedGroup 6 0x10c21f810304e63d841ec80750d5209cc7b085f10975040e13082af087e010c2f881031cf60f64390c0750a871aa425dc6890df5118620b875a820702d413087d9008611840818f6088c3010c31880750de61a840c9819d270626544448eb2887f010c78d8f3b19e60f6472c81038206222217bce851272394a09dca0b062628da09ac62f05623a44a36808d1bcd040e75886ae816b18bc31682af0be23de417b80b50206041409d830702ba0b4409a8f651d863bd478d85710da649f434486a51ec20394317863107c615043e489c108c104d617b85430c6218bc25d843f003e00d41d48671016a18b4157813b02ba152c1df8415060e0b4408182f701f217c439088cb0f961a7c35493250d1204d475f8ee70a82118225dc2f700820abc316813b060e0b4405a81050206150c3fa824309751fd6316813b016a057417b86710c5e18c4390854b0486159453d8aa7099a2a6a390c2af0c5a04ec18382d1016a0574082810305ee3c543ec8eeb0e42232a25dcf0b0e4a3b6a09dc2f7016a040c3178f791e9a3cac0728ed301f220ac34f93250fe902d617b80710c5e3de407c862d055e12ec0d9813b02c20c1c16880b51d1e3b0c78d803f026220ce07287e1a4fa1a943e9c7d900e902d617b80410976184c09d82af0c5a0bdc0388161060e0b440d980b501f219c431885430a8e310c1df87e100ea1f4c77347e189760bdc3388c57056217c41df87e0897702d417b862f1ef200cc25d813d02ae042c1148f2b1b463c0c7a68e9f1ede065411a82cd125d12ee07c862f1ef20bdc05a8027005a3a442a18035003e17c44198f611d1e3b0c01f84bb077e01d47ac869f264a1c9a25dc4310c5e183431686310c260ea47aa83d9097634e2419c61305ee02d4013802d1d22150c218860d0c5a18c42f88041106620f43ec807509771aa425d8689289613e241ec2f7008210c40388035003e18bc31885f1077e01d4354868908b610543ea483385ee03e42a18ee710661a7c99287271fcd20ce17b882b8fb2232a2a1c0e901ca3cea05ac54305ee01c43178f7901f20abc7b280410ff60b4409e81671dd602d440fc13124fa1a943ec824300f102d616880bf016a070c10e8fd505be3dfa3fdc62d1f25150e17b82af097a19c42a180710ff5206e7a6880f8f9612c23fdc4bd0c5e3de431684b10f964cfc7a647ed89621f2c76184a31eb11f2e31686310f961fb425f84c7173d1fb63e5862d0fda3d123e5c62f0c5a1f2c7a284c31be607f455047cb8c5e18b431884bf098e369217bc2b10f96009c01686110c1a17f43fd85e101b2163409d80330ce2183430a86130452203c6c584b710360bdc0ac8c57100e20547fd8eeb1d6e3e5c2548e46902b3b3424f88149037183430984b7006608a416f88199f8e3b3440a8ed309523eea40ac62d0c6236245428d911b7d203e09d860d0c2a184c0af815b05ee072c08a480182b204523fdc7fb006608ac15787cb0c1a18543ff8801027a057c17c4801806608ac3fd82b1003e1f2c040862f0c62362c1f5843f1002201c2be8ec71efe202e25484b0900f3b7c7f58803894212c23ffc62d060e3eec2be8f6e8ff71f2c3178f790ff61ffc0af8f4c8fff18bc7bc87fb1eb200cc11582b1003e1f2c040860d0c5a18c43098d8b07d63d9421f87e7100212dc76184a30ffd1fee15887cb1006362c3fd4803803e020431783e902be05542708fb71da63eec2b284a91b851fee019822b0562007c3e580810c5e18b431883eb087e20043fd8feb10063dda400c14d027a054c08589811e063cac7b78fc31f8e3a7c0ca854110011fee3fd860d0c5a18c430984b70ffe12a47638eeb100708dc53e8a9d099a2aba3ffcdc90b5e2a223fdc62f0c5a18c455187e7046e3dfa3e5c7cb1c891fc618c8b888f971f2c70f82af0ffa0b4415880f90be21fc408181051c2e386c0de81310da61a243fd47fd8c5a0c1c71947fb82421fec07684610a8239240ae8e328ff700d400f862f0c6210541d580ad1c76107470747f1855e17c47098e1f01da19c42a386fb0a7e1d2c3a693410d0206ec07c81d5032a1fc4781810b1da61fd63938fba8fe318bc7bc862d060e0b4409e81711d86385c7a2815f02323e2477587ed89862f223f0c62f1ef21fb402087e08fdb03a403a86a90d1210dc01a801f0c5e18c437d845b082a02b41d58e59083a3cca3f4d3e108b51f8e20c819d1e6d1f8601f8e8e8fb30ac41df87cb0fb23f747f383d30b7639123efcd0919d609ea3ecc3df0f961f6472247db806e008c70e47d98f960efc158808100a63f743e583db1ff6057c7e147cb87ae0efc3e58dc107960f9471f47cb877e19c431786310fb20e8c3e5842d04f60db41d4802104bd1f661f283e11c763f840af8fb68f9719c431786310746017c216836d07511f2607488cb1a723d523e0cc9d1b3e1efe00a83b68f631ec411e823720b11ec68e4824320c91eb627a92968f1b1be43b4d1a5047a411a37cc243046e412237ac329065a2fc213ac6f904ea1bd437c827520ad1cfe19693548e7b30a4649832719f11cd66518c31064e340a38fc9fb13c2291a37cc241048608dc83146f58476414a378c31d062225f235ccce106322e2a34bc64d0c0505e607f86af0d561ac49a0818d0d0215c49ab81788c9b03d42ddc05301010cde01080370751007600e8dd7003a)))) (q (q (ReplayFast.packedGroup 6 0xc1c17181ef03be3ada0f7c1590c5a0abc000830705c609842f882011dd607bc0b88dc10da60efc34486fb1ff50806157862d060e0b8c0efc4b1093a19c431686310a96131403e87ed020718bc1ff400180f2000471381031efe3dbc0a988031d8d040e0af8f6e800301e40008103026a053e0ab8e32826b01b415780790ffa050409a8431028a18b431882610be239246c584c5077e3914076854108be38cc3a4814f2706384c49c880f1c1e09cc7114103800205340a98e9f00020abc0a681551b16054c7e3867104c2203c7a68cf304da06c47358f85033a24e44d586af273a17542cc82248003098408182010002077c0af8ed312a2056c0af8e9e83bf057c73540018402040c05a82af04c217c410e800103be0bdc73a8edf12a23aaa17bc0ed03ea1d2c3a4934127060bdc110c1b7094604da000c63102b2013c09581931cd63b4c7dd8fc3036e150400088ae843b183430a87fb03de083e0ac82f88403040c03c860d0c2a0abc13085f10ffa385c71f8e0f05f206dc06f89511c26057472484a3026e1b4c3448e4503eb10d42a083c908bd07be73f8eeb12a23ada0efce7b1d66254477341038fb21854308827304de07d403c80b50ce2183430982af04c2163408181df046e388c7ac8dc102be0aac25b88151ec9077e0ef8e171c56391471f81b7050e03b421a8c0683bf0234338861300d601346e0815f00720aac1f5880707120db43f6857d14e23fd424c8f950dce0fec54941038c1a18442c6861505f21ffc7a68237144501e603c80e5041e0abc316830703be0b8416f82d103de09bc08180b50fb2232c34f93252612080411082350baa15f47c642018c623b1c0b885711d263be40d2843e80f3083c157862d060e077c16f82d103de09bc08180411e463c7c11a85d526121a7c03c41df855e18b4107830705a2040c020821d02ae05740ef8f2f1d163afc0e180fb103d077e20d820f043a055c1008ed7051206e4072810303be02240f7804104c21f6446582430d4218cc33e82030aca3b6c0bd843d1dc5080607281030836077c107821d02ba010413086ff1d460a243ec88cb04861a7c3508ab50cfa4fc418982008dff039408182af0c5a083c18382d100821f840b8441b855e18b41078307043a055c0ae82d103de09bc08180411d963a5c791883302e10876157862d041e0c1c16881ef04de040c0208071016a18c43ad821d02c610fc0d286ff0486106a37fc1ef00e218b4157820f020609bc183875b043a058c31880b5087e0694168826103be1c8407286fe8e433cbc75f87211de11bfe0f780710c5a0abc107810304de0c1c3ad821d02c618c405a843f034a0b4402086ff1dae3c1c12187248dff040c0ef81ef00e218b4157820f02c618c405a843f034a0c1c16882610dfe3bac78a87218e4215c237fc10303be07bc03881630c6202d421f81a5008209843b88ebb0e021bfc9c687d28ee306e40f7807102c618c405a843f0326040c02087e304861dc23f1c1b902060abc316820f060e0b4402085390f961f8409b421d85a2053c1718e8b1d2e3a8c74980e5051208723adc2af0c5a083c18382d103de09bc08180710ce2045c0b182e30eb63cfc7ca8f7f01ca0a1c10e42fb81120bea390c6cb26ea1c02166c0210159083e08182431e56039408181ef04de3e140ef80410562098403986a10d5219f4344820304021f8c3908193059a069478181b50632083a166c2cd1d3d1f8e2f884150aca3edc0bd8fbf1f8610cc22d83cd1f751c864de85651f6d01e63ec807888373bf47658f2301ca1c920f7c10300820abc3ec841b01d201d434f932503de39ac31683070e420b4472787e302ae39640b88e528fc719c473f875b8962152c3e547218c5a0c1c168867102ba053c73f8e530a961f8c72c41ef883603a43ec8103008201d43509383016a098441786f31112105420c8721055e1f6413086f30326106c0748103008201d43509383111220bc34f9325016a19c43168631060e0b443ad81ef025605740a7805d0a963ccc7f08edb0fc71f2c3edc1b7026d07be3ec82610de6064c20d80e9105e106420a8103008201d43509383111202d433886131d4e07bc757475b832610543388613033a1f8c0f78f328e43064c33886131f6e3efc0f7c36d03dd106e3ec8103016a18c415782610e421d6c095802300ba1f6c06e882f082a19c430981ef083520ae52387f5863228223edc62f1ce2090c2b28a470f930c7449e475b83261bcc73d47219d661f641308e7b0de6067479d454380be0eaa27ec4470819106e7f8841b1fb907be206841101ae07ba21fc055025505ee02c862f0c6210fa081c2af0206039406e8f1b19e63962081c7d9020618bc31882af04c205ec7b08fdd19e609b402f8e7b0fb63aa4417417b820602d4318826102f613f42a18f331ce21bcc0c9819d132a3a9a2a1c26d0fb618bc318826100be0eac20a8543105e39622a1c62f00be08340f1863104da1f6c1d58415016a09842f88543132a20bc727803f0e41150e13081930de639842a1874b271a1b7e11e807a8a8717c437d44fd8c623c6c7aa8e5d0de6064c0ce8e8f09770174095417b820618bc31882731eaa01640bd843f86da27220bdc10304e63d5402c8f1b016a18c42f88f5d0a8601d4002803f1d1e04ac0d281931dea06d425d86df09fa05ea081c2af04c2) (q (ReplayFast.packedGroup 6 0x39c44840cf8836033c801861305ed033e067841b2166039403181cd217e04cc0d98073271a034c3f590b90eb61dc2069c6130835033e20d80d3019e39447278041008642d486081e3045608a432c82eb028e1c2220dc41b0fc5207e2ff90be8837106c40f482da176502485c481fa19242bc85981332186128c259881e85ef04cc3f582290196008486182f7215e020485e815f2192128c8598f7b103f14f42a48a8485ef42e40e681c90286055485f90b121920c3c24f8a2e826704cc85782f7103104ce099881f10311f063698737077504ce11480210196206404083bf21661fac85c8089045e15cc0d990c3217a057c86484a3218e03b421a83bb0f821ccc144927d217e04cc0e58c9e903f207c11382d1025a42cc14c90bb217a057c86490c3218e17e4401481f819633ac115822f216a090485e90bb05fe198415a481b857242ea40cd003048642d485e8b0b05c61f8e85787e32165205693f8136900f12a41dd45dda64a17723f1d0030fc6430a381c7030fd6022485c47e381ca12a422088ef218d1f7e25490c28d9b09fc3ef90ba85f707340a5407185a201c4034843501d20bec34f938d25f24c243f186cd215e202c85b82df1a1242fc40390b890170f4c11e857d132d1b3603882fb0d3e4be43f183d305c6055c85b83f3047a1b3217dc3cd01d2236403d88cb217608f485a90b703c62c2c17182fb215d1f8e21a90030ae60f341dd880b0fc5203e3f590b89017400c1e68573086a0eec0ab849f21910bee07483cb003a01bc21a82d105be0b9416e822b217e15cc0e188f121820bec85a88cb0d3e4be499286ed002a04c217dc1c31ca2393c384805f041203e413682fb2171201e0e18770853342bc85987e101ea0b441158573053202041df88071f62430486390c306ca10d41dc873324fa12a409b480781ea0b4417f815f057643242f890b3218e430c401c0ed044207d434486d2853342f416f80532182057c86483db217e0144936829901ea0bfc03e82bb19be2fdc6ac832918e11ffe03782eb0c560dc4087846f08f91ff6219836708051fee1b483b88fc306dc0dc870fa15e0bb485f46e78112430c03480db019a032c06387e120061e3c86390b3217610d42fc827f04c6090496282a50e1e1a2437381f521911f8686180db00820f4c12180770fc21a7a3f6c5f9218d1f8686384372166431c06d80cb008215cc0448e511c9e430c4c5849d0fc20a2414590bf2196160c2c2810d0fc712a4857410d85da052c08693468fc3018c38186bf215e06d40dc90b1217e0bb461c47dfa18e10dc86190b301ea400c86380db095223ba33ec49d095219f23ecc4371a351f4e85e940521691f3e3a58747268223da3c7c06b01ea03623b8c08905124d6a3adc437218d1c8685e82e3216d1c261b88c948dff42f417190ae88c303bc1e0874b0bf21182373c1b702aa42ba35ec3c908951ac60aa90c88cfb052c857466183d6078c13d463381d201da30ac0ef0bf2117a309c2e3217917fe16f90bc8bbb15c4858456581123d0229ccb4d2161112e864841b82be42f21fcc435218d0e2621c90c6801f000c00787ce854f4d9485742599a1242e2008c43500d20f2c1c483f918fa08ec12090bd216e42d4a0290b3217e06e412c8c81002214fc330425987120fe463e8241216a42f4859823b216e501485f81b90bee03bc14282a704c210d4034935326b6022412c90b887f30fe411d8241217a42dc85a940521660d5485f43f987120a142fb80ef08950e262bc83cb050a17dc07784350e121c1438793530d7a1a241dd85dd0a52117a18dc1bb21650bde0a990bc855702840d84225981617fa10ec079062a0c6c5a741f7925207da100cbd119960c9c62541f1988e344c1938cc283df07bc602832f18b507be196832917e5053e5e8832d06522fd209acc03065e3162095c513181901e618c831f06262b72000c0790002387c000812b02be054c79f88031d7d04ae0008f2a816b3d94761880b1eb1000603c80b50c5a18c415785f100020b4418387fd026a013c0a6812b02b63b4c0c987fb036e3f0c076875f0dd21a240fa8fba826b0abc316800105a20c1c74f8261026a39ac49c86b10d02067403c87fd0ce218bc2f88fc3029e3b4c0aa87fb0a9612c440d875f093a06cc416414f92721acc34486b10d021abc9a0819d008a037c31683070c6206dc6b188af0ebe127429c87fb09f20fa41df8fbb1f6e10d43c74135855e18b400082d1060e01e43fe8671056209cc6e0804d1e9a0aac40787fb02aa07ba000c079055e0984000814f026a1ff47228e1701da06dc0f881611c260b7c4a880fb1c6e383c1378e2b086e0bea0f8c14f055e01e409a87fd1c2e391400080b503e21f7c113820100b6246a100c001055e01e409a87fd0fbe089c57f41f1836e03b4318843f034a064c70d857126821b940efc53f03a904d600081df026a053c15881ef0042013457f41ef82be19c404082ab07d213847a681ef0a7e3f0a0f7c62f1da63eec7db84a907f1077e0288102829f04d403c8155029d04d6338854b03be04d400081ef1f8e07c403e8103103507c6316863124ca07c20f7c1df0ce2152c3068613096e206209ac13502d1077e00080790ce218bc306862d0c260abc18382e303be39240b189b71c46152c72287cb0a8212dc7ab8f5e83bf056400082af0c5a) (ReplayFast.packedGroup 6 0x8f412190b7216a42f4a2a8b0b03c60b9421882dd05221c2486088f1218501de08690cb003a033c03b90b7050e036203bc263021a007406794552186066c863801720060f4c00e802d1ca2393c0998077216a2c2c0f186590e12430415480430e6e1aa43194263802e400c13182e383c242da153c1ed045501de00b900307a60104218802d019e01dc34f92f90776201c37f867c84c70434865801720060a3c14890c30886098a143c28f002e400c21882912186098e1e98694821b007400b9003019e431c06c813307ca111c86190c526d61cdc3548263050e266c02090b519d6043485b4287802e400c11e82430aca42da131c01d218e005c8018447218a430c9b587370d520f94099810d216e161403a8017200600b47288e4f000a010c02090c1216a2c2c0f1870905a20bac373410d802e1b7c8014017819e01ac00e83f92196098c2b98017021a42ec2ea85e101b10436863801704c615cc86183f92196007403580cf086a0f2c06c8447054e43143a583690bb5005e131857321860fe4865801d00d600b47288e4f01ea42ec86384350796005c85b8585021a090485a90bd00a22c2c0f182dd007217b4384836306e643041dc90c526a61182086c26307f2432c00b90b70b0a160c07a90bb218e17e486183cb086a15cc85980cf1ca2393c14390af05c618543a5874f26a61c341dd86f7093a043485f428781ea42ec86390c3079610d41318573050e18543a593530fbe0eea143d0c70a7e42ca00bd0c3218e0f2c21a80f52176036c06682630ae6007485984a50502005c1c44263a18600748598263216e15f414380cd01b603d425290bb218e0e2414084350796005e1718eff002d0a1e8618263216e15f41fc90cb003a42cc0678661050e42ec17890c7218a10d41e583690772499c37d4287a16e007403580cf0476036414390c68cc3430c13190b70afa17c42ea87ed2175175686183f92196007485980cf05e20aec86390c5069e04cc21a83cb06d20ee40dd853f11161cca131c01d216601ac067822f1a1208ac67587e12172008485a826301b202041df90c70cc217542f885f91035175685990c70a7e04cc2188089218601a422f87d90e9a09fc34090bb03b20d3c3b742638112430c03480db01ea42ec863827f04c6090421a92cc8b9f0144a0d456599d642d21fcc3f90af2430a225c26305490fe6863844b21860f2c2f98133088642cc0fa874b26a6127c1dd4389850210d41e5857d0c2a1d2c9a9939d0ef90bc6223878e85c742cc2a086b0855310d41e08728854f42cc21a86bd0a7e1852143d0c3216e0a0409984310e5a0c6c60341b380d204cc21881e303d642d485c827f063617e40d94259838a071c38741e1845e431c0e0d0bd05a20b8c16f90af04b242fa0bfc0411e8e42ca096d0af03860a9a04bc1bb199900b686183f9005a42bc0e290c3095204b407c8291193a00cc0448286801f08f40078714805b42cc0e090cb0712042c85881b503c2173c0168027019e05fc06c80db012e42dc09680330aca0a1a0f0c1c12196025c2bd90b68383173c0168027019e05fc06c80db03c242fc04b90b700ce042c8588087021e04b401a803303820bc4862843d199a4f5438287d104be42e42b285d50ae60b442f483450be20d3c94982a92175173e016817f012e160625290b6861b0b8485e417f83c242fc04b90b702fe08ec85d878b217905fe8618097216e0a4480d90b90862019c08590b1010e04b407c85812196111c86281c10b9e1b6c186817e8b0310c408590b1025a16040e08564894b033c11d823d21761e3c80141e18522042c8588087025a06fc04b90b700ce1d6c9ea942b01f200cc12f90b903c22044191870085e3517c20685110a050a4609990c6850f097c85c40978c26025a096c287006608a4143812d21960a4440f413985e204e2096c28701f200cc3688447218e430c8628707045a0b44396812d215e12a425282f1a4fe14aa096c033050e1c1c1168e511c9e043c17882ed217e341c096472d879a1af480147078da217942b98447218a430c14380f90066033c12f90b9051242fc1a68f8305a21b9e4bc90ae8da30a1c013802d0066033c06c825f21720a2485f822b0dce1f4a2f6c5830e0d0a1e85b8287203642e214cc1bb0fb1088660588e9057504b614490b8801b070c9c6806502661dc485c869f25f204b400680150d7e0a3414190b721760a6480182211a110a660f582990fd509660e180650266106c2f6869f271a4be49928131002a430c21a86ed0ee215cc12c45ed82660f9403a441b838600240028041026242d43698ceb0e6e08862b986ed218506ce0448263258904ce07690b2819f430c06790b7026642bc0e690bf051a431c85980ed0366400c1e68435044208f434a4221819e15f485b41b3826642bc0d9815504410b4e1e087848443431c09990af216614fc86485490792127c0a18d368367431c21a8133215e072485880870366033c85b8067216603b40e690bf051a173c342935b26a6035c1df87d90be20884864849f198a0eec66786750ae617b48654133895204ca110c3bf07d21cb48604133a18e42cc21a80ed11de400c22590b3218e06cc076854102664d04372875f063a0762099c0cf216e088409982d285ef0a1c41642d385a642fa0a3c0eb216504ce0d981cd039642bc64f86d081a7))) (q (ReplayFast.packedGroup 6 0xc844c6426d84da126a35ec63b0c6a30c2358c36f1bdd04a6091812900711a8e32b879a8407010c10146338882201a0fac0ed03e900ce01986328d2b105c3fe45d587ca17520e1c30303850b4e21a82d285e3024c178421d84c20872133d2ff04cd1a4e06e886c8aeb127c2ba46138cba184a343c50f143d19f632987c683930724965467b8cd61a8a330c06b1a5518fe2d48a968c67007c4ad41bf837e1c8a309c6350c7d17fe2d690748bcb34d46a485291a81177671487ef11f5176e02d92a2837b06f445c401784e6005a2eac041048618ca2e1c61b1e8515962f090dc8a733b0491c4507a7d215945d5850717be14e42948bc48a0f14e45e285651756148c5dc896b0cd6141c36a8bdc8acb170c283c5070ac9173e1158ceb18bd0ace15986028b970c1475045c58cd6205a2e1cdad17b916163258e6916163c0207bc07f014203da2c0c12907321122283c9e50a0d15965ed85b5141914e647c896a8a6b14545c245178a2e151a283d3eb159d046608c84868a03140470285d31c1114062e285c91c0512be7038e0d0b86382a252c395252111864e58994854f0a9c17c444b87f61d9c2de441b86262bb20d9c145258206cc58c8af287f3343438d822a871304f417e437da5320c1a1b9c31314750d161898a3486374bec5f0430d98ee0c4c5c642f7886a23ba171c1b703a90aae31382c9058e4a1a148cbf90f390a362f28506850f0e5424b426d8932063a131c26304da29ba141cb8916fe0e045c0426d86fa098c1bd8a5c84c723141be425d885e1444a2f842a84b30bfc1ae423d84da173a11cc6510a0908de1a28504843f0c9c1978ce884070f7429393971e8d07b621e8ca483d7015405641e197da2ffa0eec36f1bf1075e0eb87690a7e39ca0ebc6f9048608dc29f906e838713dc327840e838332c45df41b380b601440b3419b85ba089ca02895d268a1c220bbc33f0f39033e18e8176818f01bc0ee40c38c322ae205fc319174902e62d78a8480e70c545ac402d8c4e186417a401781e6015c057925d26f100462119188801f072c0d4400d81da1e82003c1e319d6082c95a88b6800b001c16880b9216e003c857800500221b344074007817242dc00790af002e400c002801101b600b40678007217609fc14190b9217e430c0f583d311b2031c2ee869e800f001400790af0022001c36690b8800f003485f80b9216e001c00790af002e400c00880db005a033c0f580c721621c9401d8041216a09b4104400d8022431c05c90b7000e003c85780172006001406180bf01b6106c039869f001a3bb2063ccb504ba4adc28982aa817342f400b900321660044002828121760a3485f8359000e0a3c86590c707ca02e497483070cf63f343d6853f14b502e600b90030022036c05c90b5276e1a7c984800501860b4440590c28173001414082f6800f004406680c70b02005c40c40058eb606cc00390b7000a17fc0e040058636001c85b80b9001e42bc00880db002e400c03192ef000a010434990b505a22c2a05cc02d019e3944727808b010e431485892b70a0219ca003c1c3001e42bc00880db002e400c0cd90bb01720d3c00386a50d4e1a0438690b3054606dc19181d6800f070c00880db002e400c039831b0006001a05cc1c30366003c85780b9038a001e0cd90bb0386003c857801101b6005c80180630d7e4d6c9778f5b0d3e4e74003807b043e0ed486140b9801e42bc00880db002e400c04380b921623c44969419b838606cc00790af0022036c00b9003216606dc96990bd05a20d640cd80870a71066e00790af002242cc0db90c701b6005c80180630d7e1a7c0cd41c38022033406384a48367003c857801101b6005c80190bf038606cc2e590b68367003c8578017200642cc0d98b0b216a1c0c0e0c01720062c2c12190b4836706cc85b81c1218d07760f187088383005c0e090028367003c85790bf0386004406d80170b96400a0bfc53f0a69003e00781b3216d003e861817f25f2431c007849d002e400c1e684350afa0eea0d9c17f25f2431c007849d002e400c0f0857321861d6c654417f801e005c8018e511c9e06cc85b81e10cae05fc86484af03da08a40d9872082ff003c0088017200606cc85b81e10cae1a7c86380db0192031c0168e511c9e0f8c0bf8d39216a430458581e305d61c220d9c69f002e400c11e8011218e036c00b90030337430c1e6807a801f00b4067814b001e0c3485f400fa18600b4067814b0eb60b440cd90b70afa004406d801720060a3485981b9218e0f34007419b805a033c309814a828f131c2668cee80230044861407180860f643194011a18e01c400890b70502005c8018239028e0f3421a857d0d290046863806f00e2005c80180cf003a09141f280d90336430c00890cb0366111c11690c505a2096437f84a9027214ac00287370d5204320cdd0c30ae6005c80183e500e2051c00890cb088e43149b587370d522362099c27f089501c603890ba825b1fac585827a821b0f343194077846a0774020863304061a1c3534071802e400c038857305c601c42be90c280e3005c801807700de42dc11e87f700ee043432c806f067601b417c90c3002e400c03890c6821b42f403b810d019e0d641a58bf70575043600b900300de42dc11e806d052242fc146812c80ef007400b9003005a033c7288e4f00ee) (q (ReplayFast.packedGroup 6 0x3ae4d38069086a03ac088935310de45248879171037e457a088c6e502f203b43af81d322ca0d548ba40eb826205c4369873710de484c92391a1037e44f204ec9a70bd610c4075806902221b64372809d02f205c48d791bd0d3a462a0bcd14f229a03bc2804111a6a64d0443783bb0262127c8bd40eb934e026404e86e50dc24d04098916f22ba451c0c6869c813b03b40ef4099a36247042fc876c800f078c035801d07fe19a41ca808f0f5e04841f480b7000e024ea028164800f078c035801d07fe19a45858051071a2c641ca808f0f5e048405b8111022a11dc00381930cb2037c104827101f2102c1688573077e269c09886cb0da64c1c39b809910de46fc04991388133467c922869d2421023e0f1806b003a0ffc33480f900a22c2c06f838d072a102c58c85830cb20b442b980b707d20efc081809d02f20564a02808f022a001c4d38477013203ac89f4179813a078c00e83ff00a22c2c06f838d0b06196405b83e902063f14391816482732eb43338be281d744e489d843b02e1027602881e300d60fa400e80b71616196406f83ff071a19a41048261072a102c2c182d1077e040c047932302f217c404e87230eb6319204ec5730c42498ca08830b1c9a02742298964813b10dc336866b047a065c07586cb0da604e49c18737001202743198e76832f1a2c75e408f811e19bc6ec8f7c82f301ac02881e31616007406f83ff071a0e542058b190cd20b442b980b707d20efc0bc816502124cc421b830b032e066420c845b0e964d4c9a087fb01d63b8211ecd6f1aea14a46bb41999e723b947fb88031fc9065e72a8e5b1d02200c73b417983c60074585807f016e014406f820902b2501412f82790eb617840e7945482e31f4c098416f898613345424007816e001c88841398da64d0439b86e507723cd47f68e771e1e065c3af40eb8ae204dc2508f1681bf078c496820c816f00740f1805100d608a4106813d0cd1001e0f181170222001c05b80510fa2452c8b19173134e45440cc80fd032a0d540758ad704e2074c8b086e3260e1a7205bcb4905c9001e00e83bf03c601440358ceb1616001c0b78573041a24b4130838d072a19a4205813d22f245dc867843b0ff61cbc9c1893922a10266049806b00a2078c08887d107d20efc07d8b0b05a20834496838d0816269c8e291bf0f16470a049c06b00a2078c08887d107d2269c04c8093016e03ec1df81e31616001c168820d04c20e3449689510816440c3c59106816f04446d783e900a201ac0cc914b1dd245dc8679173161608f407e806901be0b248b08811087645e2049c05107d2044404c81e30fa205bc56b87af04e2064c0d580930a3214748a5916322e6458494b860306be0d54187876d18c616d45134093877e15cc1f48111013205bc05b89a70272074c2f680931ac6466c91f86d30e721cdc27d852b077649142188e428273269c372817126821f7c33140b7816e03ac90e84a30f822baa049c0fb07d2044404c89a70ae60efc1aa85ed232e48742218c9701260c9c09c922082e303ec37286e326824c1c0b88aeb05a246743f5869d241d02664d3924922fa468c07d8195013244240b7922306aa03ac0e986e50dc64d0498381710d3a0b443f592148133065406f804502f2026413080068bdb1f7c2518355243906660f1914b22c6433c8a881b503320d548b982e5a80a45b2088c11119d63ad4028810303c601ac114820d0ad2023a088c1e300d60074028820d0cd2044408985690efe17b41f4810305c91f7e8b984a3247d0b9679e81650c560b94585477f9e1a17b400e83e900a201ac585877f064a1b3608181e3041a05942b483950d9a19a417281130c5619b48c480128eff2c2c16885ed0efe1e8413091732436254413991008eff2c2c16885ed07d20efc149877f01261e848b9923f2492491407d81b70f151e86a028fb08eff078c1ff892d0455110e8b19223243a489457584a3088517b600e81e300a201ac08587a08333065402281990efd024e1b6805100d6078c39d80930206111c5858af5163217b41ca83fe8817102c22394608eb72c2c46d82ff1f622d241ae4439887217dc22f444388861f02205c093088e102c366875a811f0e34047866902264d623e9c4a30f810b260f1873b0592040c10681650ad20e54172862b08f646223e8c395041904260848c8304191e86334820c8f17128c09c43ff80a20ffa2fdc45321d217ea3c2c9950976124a181c3030c9e2032213c42713791df602b820c8ee30c5c189896e8edb363c6fb8dcf097e36a23b4c3b507791d9e25e8cab08411d6e0378039045608a423d8c828bdb111c1158e3108f617b20dec4a103791d3e5e5852d17491cb629285231a7d1ca62388dbd0cf11c9639289430b2a24fa392c5990b5e273a267c4cf099a2c12391c06b009e37f2390c321063e4ec238dcbb109862e82387c70f03511c560d481b10a264b82387ce5703911406044827f26b512be28084ae8def1bdc14f86688e0f127c250916e8e0b111c71847038e7e31ea37fc6ff171616e450547019342168c49b46ff8b462e4237bc6f725211be637c85af0b72337a37cd16b148d1bde5258207092d1b9e14f92868dbf4a2c25d46db81ba1db236ac1150ab91b4682792e68d9b189c16492868d7f04fc3e641f1997a0c4468841ef83de07c224dcfa90626) (ReplayFast.packedGroup 6 0x34da31bc0a90a3e06b216cc2d906261b445c4421f8c6e2fec31b821f189d18de38183270e7e30522f6c5a31aa117ae5a1831317d1176e586831f171d01860308f8a8b7f0c4c514442185ae1082146c653051916f602c81b080c319ac40b8060801f08dc0078504852309dc13d80f3057506fe33e82908037006c0df41978036065a05bc01b016d027600d809c8127006c04941118036044206fc01b01bd163e00d85da8253006c094457780361bda2b8c01b0dcd06ce00d81b28557006c155419b8036066a2aec01b0ab9153600d8780896f006c94a429180360a4223cc01b0e11088600d8220844b006c112447380364d62237c01b1495110e00d8cc8855b006c156442180362fe2207c01b0e75102e00d890487db006c58c435980362aca15fc01b0cd10a0e00d8e9084eb006c94940d98036036201cc01b007106e600d846e825f13d474140af8de2264c1908b6680c301841ac406f97160c844d0406180c201bc28981b880df01bc0578283057e09d4097428385060d66057806e8507006c7c782bf00c20a0c23986531ae219f409588e51d72055c967428380c201bc47c84c509f2144c1d192831fc20c4c141412f825e01ba161c313170d0afe15f92a103bd0afe0ef806f00c218b43358311062e39e44c9406f857e31c40158c7880c30324030806f04ea02bc030806f00da09d6335925d0002187497e882481930324097c31506262b02064cadf063e2d42037c1df0c5a0184335925d00de02be189905e80df19ac316925d00db25f41908b5080c3018495080c9015e01845b5806d025e0fb4671406d98da0fb463a406180da018413a806f17ee0d641618d470b2a3512161c359058634cc2ca8d2e8587119c1b58d651abe154420585c10aee38444ea8c13161a0b0c7d98e38881715441fd92e50ef223a460982c30c8a1b3a1b5c5af0b2a297a1accd431a5a354c1ac8d510bbe0daa1acc3fb08ce355c2a98637081617047088c0f058619dc35a85bf04960d62205c3fb0b7a1de447486cf0586303a1b5c31506b32754583406f84ea01840378bf70622339c2ca8ce080df01bc13ac06118e231e42ca8bf718e501860368359114a077c030836b07da09d41ac43ed87f60e0474184bd27e61d5c35a90e925c90dae1ac83130a0d0186030835998e231dc2d58a2885b331c463b85a718f10afe9508f8e84eb0c4c5c041b98cd61d42064c0c918cd04be1888cda815f02bc634411b881631c2064c31119ad02be1888cd880df0c4466f406d98ce0c4c5bf406b98e201861898b88805716bc514402985be1faa00dc82700360c1400d86cb0236018420784f710b1009e1b283828037006c3ee87d6803711e42f5806f004e143c2f68f13015e006c41382ff0a26163c221865f0f2a1d54064802906f21a6c3e1402980d60fba013c5eb0036209c17f806f107e00a4013884b1062207441c84cd08e21e543aa93f306f200ac2708523106900ae03583ec805301ac27682d909220fc2013c89b0bd601bc338801b104e0bfc08d8f6900da00ac01380291ef61d9c23e82cb0c561534189887910a64b2443e401b8ae201bc2f5836b025e1af42768827057e3994221865f0f2a1d54036806b003605842898117096e1b62097c06d00d612f40b4406f9e3a01ba00dc06d00d6009c00d8ed081931f141908834815f23fc46f406f80de1b34097406f86d601ac67b85eb0dc61084391815d036206e4397882703621b54064806f00d6006c057866306b209d2331c6d51ed20a1c33987f31ea106e641381b10daa064c1df834f1ed201ac3978a6b0ce6198c3f981b91d1e388c01f89188e5f3da4035802b003602a4339862f0fa91c8e7b4867300de01ac00d8029123639247bf82351ec91b8e037806b0daa1ec236cc809106104be09787b28dab3da400d8029123619ca366c31706422082365c4f50d7b01b403581688d3b1484339469b91fe4a3225bd29d096d1a2e2878b3c8cc701bc035878c8c6710d41db4623a3fa15f4921461d815209f22f6c06d1ef60afa2f5c4f310e915fe261869a8ae301b403584e102d114060dd81d4896f15fc467447980c22162075c0eb22e911de4a989671595110e31c863b10b510ee313861d0c4618a46f5858c88170c5458343ff8ab6078c2a243bb86861e721dccb15163a130c58b430b924e0d1a172c04f0101028e4f48b2c8107020c05142c9936a26bc29689c48107020c0ce819521a108f691b874f1765038607090fd01de43da070c0e101c6485a0efc1df25c6234c6aa85b91549077e0ef8d6911c62ada0efc8c711a616ac53241d38642252a0e2c4770969070e02881e3000e0ff41048dc118c906fe1758145016e1ffa0ccc1c50952205431941978cb612dc3e686210c52044204cc5a30131063653a8d830b5635f20bcc6390d7905c61978c6082232dc457840eb895212849204099998e0c4c5ea4007800e078c04c8cea81bf04a422440b78cda18ac04ec47b08f200e204cc051041a155c42240938c4a1b52047d2d50e91001e0f1822b016e00741f483bf03c601440358b0b0386037c1ff838d072a0e5c3348b1908160824047827304e21ebc090800701261e8436640938242064c07c805101be0b442b9811508ee024c0d589a70a32180c04e867501d60264076811102624d04372875f03a6337490f4111a2de45748a381bf2219))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfe2dc85a10dee2a242918a928e77197403e819b13ca0eb427c82a702a21b3c0ba868b0c8a1ce62dc85a10e6f28dc18b893e889b007424b8545074211ba153c2ff0c5e0a9c0f387250c2e18642269290854f18bc24b85450912187c3138619054d0eb617f82a10c4e0eb223cc62f003a11bc23c92908e4708ac17a470b99d60bf2281c6190e490d6600e8497071e0d621d6c1e70a8907a639c872f0cba01f40ba8723073e140c39c82ff071e00740f4813d0e1600e20f4c65d00fa066c0f483ad0e46140c39b84f902c51ce6281801d00fa1c8c1c7839f0cba07a41d684f903360d6409e873702c6020407a8b3a8e6f197426286cf254a1e543aa837909f2045c0ac88d5090e29542d18d2e8a07007403e8723071e0e7c1f6819b03d219741d684f902ea1cdc2b485030e7204f43c2872f0cba13e40b54739803a0fb439b81690102070c06593028e6f18bc00e854506b2189430f8619027a0a9a281c5030e5f0ff430145038cba01f40ba8723073e0e3c4f281e9075a13e423081650412272c0cd86cf098a18bc1ad872f0c36235428186448e5f49e494d847c8e4b173c17c4723833607a403e92910ab21864313861f0c4a19741d684c509f205d4317801d0e4611bc09e8725010203c4066825c8e4b0a9c17f8b41015d1c8e0f4807d092e19741d684f902ea081c39189488a07144446085028e47125c028805b05fe05aa1d6c01d15760e741d692910ab604a2385c205129107a60cd807d0cba07a42aec175015e16e42d0855d127d1c261908b868def16e42d08a9c8d9f4ae453341e983d20e7c1c782ff003a0fb4150c5cf263d07a617f8497252207a431393628337197403e8175116e3c040cd86cf00be155c32c801d0dee2aec2c683ed044e071c01c81b902523df415046f780be155c32c862f003a49ac1d28b1b09f2131473481c306b6320c385801b05ba059a367c6590336197403e88b7073a131427c8f010aae0e3c2c681c306b618bc02f801d044e00e41c5c1072675066e26d81450cba01f40cd8b1b188639320cdc01d116e3c0402f838f07da18bc2ab865907161b3c0cd86d5085b19bca3083490c0610b413992d68dab155c32c862f003a4bcc0638e688337051432c8adb03360bf2367c8b71e02017c2ab86590b1a089c98246cd8caa0d0c282467786220c645ad46018a1a19ca2c1c5fd0c06000459342d98b0611dc16c87c88887007422142d98b460b622ffca490bdb0c6450544438506180a03ec44300fa07c62f6882b0b4607c22f6c5950b5e04ea2c1c65d0b2a16bc392855d863a2922236c4cd08da1f9a297c5950b5e44dc2668a7c88ef34442d18a4688db168c53d43f187e211b21ccc3991535110e03e854d13ca110a1fcc2ff07f111b655485a31bfd110e14485af0b462cc45e643f18b2a16bc55843998b4637c20c1c5130306235a1b5c5ff06d617fc2f68a5c86770cec23b407d80fa0bfc1cc833d06b90e662a6807d05fe4fbc00e827506c10e2e2f0858686eb007406c433b8b5e0a261448313063e277a176c31f04790a264fc831513b5061651f83131425048e4f38a04812727d487640898c6219b4236862a80fb061433b808909da007403e822705da0b7c1f5838b0252059203ec54d0cee02240c285fd0bc213b400e807d07e60dd419d855d00fe04f4091809301b1099e7928266830b19dc04484ed0a9a00740c285e10512050485383eb1df60e2c4ae82270b06071a144c54d0cee02240c285e109da007406c807f07e501f6276807d07320fc20e3c631037211ca0c2c5fd0a99001e00383ee8113153433b900117ee1cbc04483250e45029e73186ce811315345fb8677200222fc04486d518450226384940d0dee19dc32c854d003a061404485e10c02161c3b7855d00fa029c1f7805f04f5022637b87370e1250342a68677117e089c800872f17ee0efc32c85f1003a036407b80db00fe082c2fe85c10b060a241f986cd24ae14a4051808905ba180c10580d901b6064c92b8529038e14bc051808902ae05748a9844308be02dc3a5874d00764e34340807503aa411a044d1d923a2469c04491da8e6f050439b40f781b20a0c07b46d58daa14a44b246d59cc61b5239bc183039d1cbe45f80b88e13153433b8bf7117e1c242a6867720020c9405c87239846435492b47098cb21c2419d85c78b8e0bd2384c6770cb20cec381d36907e51bde2a68677200222fc5fb8c23047a0c4c98540b981721b9c2d786f1a5a23662373ca77098e29e205cd0db0986133405c46cd95de1b42144c6cd0daa495c1948c990b5e28ba044c1c700d2022414487d88dc7495c61146cf9f4a1b3a36cc31914051b5652185af19fd1b4652885af1a251b3e4fd85af16e51b366e385af15191b2e00982df01751af613b877d04f11ad652b84c314a919de37c8311063219da34dc31d063202bc2dc892e8127072c049458f8b5e16e43f844298b1e10a233bcb510b5a2d6a2c5c5e10b1519a64a08317147515362a6865d128e16bc2d383728cc718941ba45eb844e0dd22a6c54d197e2f3a2a6c5b50cba28d4189894688eb344416cc31d138d0b0e23a854c80db348c015c02b11620c5c036802b91f20b64331802b058614946dd88a485b323e44f682d91f1e17ac331802b065e495c2e0831506262754560402b805631c2331c06127f119162f285250a5a) (ReplayFast.packedGroup 6 0x4f47d842dd9e0201f20e3c5570926196418e4169916e01f20a4c5570cb200747348227000e3f3c15f4007800e124a00dc07d0aae196400e8113053e1514948801b15760e742c681c7038619b420886ca803719740a484f9098a044c03e85570a8a081c948829f0cb218bc00e82e7071e39a40e1835b0ff2006c16e816885cf19740a484f9098a01f42ab81130a8a081c14f86590c5e00742c6803903860d6c1c54149822601f417385570a8a081c00e8abb08d60a7c0a4803885cf1974173862126710b9e03e85570a8a4a4436a862916710b7e52085b519c9071e2ab83a1038d0a8632c83ff1cd1033e10483ff0b19022604488bf019d09660dc824f82523072067c0890a6a033a0f4c01f0742113455d862f003a4a44312861f0c3210a20cdc3bd07a60f2c762901e819f197403e81750112044c14f81e91636066c36791190c6a27942fe824f040e09641bc928b081e4ac4535850d0542050406742a18cb63fe212cc11300fa022412782070bfa170432e817503d2066c367829f0456007494886270c3211bc7e7814124ae04f474a424f811201f40898603056219740ba81e9053e125c4de8afe828344640a086b509862bf20cdc07d163622dc2ab928b033621dc301807d125a178432c8e690c5e0074141824f05ce2ca4646424f8cb239a40098c8314d60bac286818f039d07a631785fd0c0607a411e844718dd08f615792b124b507a630182af0bfa18bc45b8f010bc20e3c92d842d1a3905062dc85a109922a22089c2890b72032205fc46f252102c61cb84568113050408980b1017e01f404481e9003a07142bb80350066308c11e8313049e28cc2d18cb2849f08f418c91cc849b291418c8a06828301f4044801d0cb605142708141017e044c0e2c28900f234a20a0c1c50aed044e058807d01120acc0a080bf03d2007415582ff04b20a844f28113064a184c4e58a6906f20e5c2fe871501ee170408b9257152a1d54243931c828301f404480bf016209340a085450ab61864312801d055604f40908115030208ac179424d892e15141cd818985fe09320a0c01d092e317c15f40b1811201f427380bf011202c480080f7831213342618db90b462a12058c089016202fc80080f706f2184c177814105be14a498e40f7816202fc03e8089049e0cf467580d7003a0aac31792910c4a187c30c80f705ea15da016c55b045600b219ec24f01ae01f404480b1017e007415584970a8a317c1cd861908de08ac17ac13d05e70d2417e42ef8cbe1e543aa928d1f4a2db41888b54819f197c3ca87551e964fcc06792d885d305641fa42df9b36168c53c41419b1a168c53b40b1811201f4089839700fa02fc04482ff13ca007415582a101620ee40a081898dce137c2d1831317350506266832305bd02c603e808903d202fc17f8113073609342a285cf13ca272c0a081890c5e02c430d8617049e17f422383f70d39050617f833d02820bca127c0bf18dd02c605f808900fa0bfc089839b049a15142e789e504120de400e82ab0542184c159862f0e4a0bd4192879f0c0617f4223824f24f23c9405881551fed093e2fe85c108c6495c7a58da70b462a02126c01d049a04f4237411393ca18bc94884970c4a187c30c80f7922a0fba05fc08900fa39f48008557116e1964780831d071a15940f4801d055603dc089824f09120afc2b883ff081a0eb40a3848b190611f428982e9017e1c6c17783130986328a05fc0bf09be0ca418988051731137e64484c7191502fe26684c3017d122e7928602875b01f404486591e020c7400e82ab06b60eb4641448982424cea1d6c08900fa22dc1cd8f0104120ffc33142f9a65e2db2174d3f509bd093e03e8089022639f4800824f028e0ba417c431d838639a217cc07d1cfa25fa177cda1098e364a174c4cd063a0b7a0a3c14719fa130c6784167827a196417c81c302ce02ec084424f80fa022445b801d05561964317855707360ba414f80b71cfa40042b8813d022603dc780838d05de0eb4231824e875b11cc7be880106b50bbe09e82f903860d6c083816685d301f4044811312910b7e85089a8822722dc1cd85651e02007415582b313ca0dd4104833d02820ffc70040f7811201f473e90011e0222dc1cd85650aae19642b9801d05560efc31782d1097a0fa47348227057e02dc104813d13ca0664641810708c6044c12780f7039e0b7c7d8424f86f20a9c1278319174215fc5d842a7a54a1e5459f8d94849f26741908b7c833309440cc833483d30e541f584a51fe607a4126815f1f7907a60aa8fbc83374a443c185448113066c044865d0aba01f20f3c321127d037e5b48a408167189c385408983d2066c32e807d02ea27941d680890166079c06f8bef0e7e032206fc65d00fa05d40cd81e9011202cc09e81e7089a0bfc06f85690c5e122c0a6835d01760ba206fcabb003a4a44312855b01bd079e09e8b1b13ca079c9608461049e1e0c948424f85fe18bc00e861f0c3219840b541e785fe125c48186df00a605aa059c2ff13ca18bc059824d252215140b281e70922305c392424d8c4e140a059c2ff13ca02cc24b89030dbe014c0b340b388c20592044c07d03360bfc4f283ad03d219740ba862f09f211fc153813d02aa0544460844d03ce1cec244856901660d7417782e901120924129824f049a46240da86d70bb9)) (q (ReplayFast.packedGroup 6 0x16e437b8aab14e2107c5494139805a04a637f811b805a16e42d081e6819f39b40ba40998132033a089c6ff02230c84380410f800e28642d18c1081130224568831516c100960128f6c81bf3bcc77b908c805b00b491980df038e0c4c63b40df8b7216cc1b940b390a20e92016c02d003619745fb8175016616e405740b38d3627ec1908934805b2794089402b8e12267a00dc02d0cba077c01589e500361be2015c65d000e16b4015407d86260c7c573402d805a01f42d7811a80fb04e44fe402d8b7216b44f5831f1411006e2c787f4800f00b403e84e7016600b403e84e7003a006c016807d15762fdc00386550cd618bc06f829f040e205c11581b902520fb423c862b027a15a40b581150d160d0c96f40df80362fdc856833f00f21bfa003c02d000e01f400e849707420e5c1ce83911e0202dc37f85450bfa0624312855b1086093c343873f02ed031e1c79290805b006c474802d018e037c18889f90b6a2d8206fc9fb0b6a2de2063c319262d016e02b805b036102ce919801b11d20c640b385b305bd00b600d807d0bfa178c5fb8111005a02cc474819b0c5e19ac32a8569003a0aac3158bf70e16043c06385c70e0502ce088802d00be006c2fe85e317ee195437f88e9038a49ac10485050686110a016c111003601f42fe85e3003a2fdc32a80df005a0d0c301878f07dd00b6948855b045600b405981530331037e00d811100fa2fdc003814111d21bfc0e28b1b04420d0c32a87c7041e23e430184430a8e0ff467989cb08c2346406f420f8036044403e8bf7000e050447486ff038a2c6c11083430caa1f1c32e84f9041e110c4e5420f803a006c03e8bf725221564335862f0caa19841074221803a006c03e8bf725221564335862f0caa49e411586ff005a02cc0b5866102ae083e5a08176838b001c00d8bf70cba180c1fe851709f2083a088c01b003a01f45fb8655092e15142ad822b022249cc15f88e902d6066e1a181c48223006c5fb81110dfd05ae3138388822301f400d8007022200745fb8497028215142ad822b0ab2189c32a816b0d9a1f1c06c860301e603d461689b924ee240c613928b03364b8447c80df8632037a0cdc01b0caa4adc9b48b6f0a6e235438040df81be16e40cd893482d701f400384970a8a156432e84f90442240c613805302c6089c170816a844f42b400d422180fa006c088854506b204f432e800709f2007400d807d17ee156c11586270caa0bf41a186030bfa088407a820f91aa05de18c80de82232fdc2a2855b0c4e195419f82ff0e45001e0bb80070222065e91882f28223083c003c0070221052649785b512d904460a282a10036089c05b801d00fa19ac31782590ad2017c0cb81490221065e163819684b3096494842a180fa05142a282598c4a2caa113c17700362fdc9194177844e05dc00d825906320b9c2da85a31a2d096619f83f8844f05dc107c01b0cfa00741dd80d90566071622181c482ef05dc003c01b0caa19ac03e862f003a155c9798e69044e0afc003417789b605dc0f4c4dd0a9105de03e865d02ee2c6c99c4197803619f41dd805f088608220bbc197003602dc0bb867d0776007406c807d0caa19ac317839f071e0fb430185fd04ea03cc0f4856908162ddc3db83190e72037a0f4cfcf06b105de03e801b0cd618bc1898319064207a40bb8ae112f507a603e92910c4a197499c4197832e16cc0e3c5b50b7d065e00d8bf7063223a40b3c2df0b7229320a4c29f0225027604e8498819f2b3418a8b5c81330c7c1898ae881130c7c430401b811201f400d8099019e02dc1a8839709ca111424b80c30c520fd40e1814d041d033e03e8099019e006a09cc31f13c5033e28a801d157607a415082588133006c0448099019e168c2da8bd5016e0c8406889cc819f033c03e8557013216d4044929106f2052409c8b9c829301f478080990b6a02240678dd100360524279816705fe065c0e382ff19e9071e04484c3063234020cbc01d00fa155c9488f0100be0e3432c831d0b6a18bc1ad847308c633d432f87950eaa30020a4c09900fa155c94883790b6a022406785b91a6234ec3338d6a819f006c03e814509ba155c317801d1e024a4402f80cf053e065a04cc089013202dc00d80d10291042650083131459026600e809900fa22dc1c682dd00be0fb42ab801b05120a7c2b884f30cb20c7402f933b24c604220b3c01b09e6007403e88b7071a017c1f68557019e0a7c0b385708133022404c82ff038d026616e807d0aae4a4432c80cf05ea39a40e180892466006c03e862f064a02647e8835c864b48cc36f80990a3219cc1b082731bb10bd628b801a819f155c948805f0cb2033a0e3d23301330c6416f85b31499006e044801b0132071a179ca0b0b36283a173c2e714990bae06582b885cf166c52441c78112006c0b7859b02750666313861926d20fd20b7c373141d0526334859b0e6d02662da8098816f02dc32e88e714c6168c6ae40b78b7216cc2d08aac803701f400d80b7072e071c27683f4816f022403e801b029205a42ab8659016e0c742a241699b1e16d4083c16f0dcd02de03e80b70cb239a205bc07d003619642ab862f02d20e6c00e838d07da089c05b8149007204f41bc83bf0ae60b440cc847308c6041c17f82a71845041e32c807d0aae18bc00d816907360e3400e8039020e) (q (ReplayFast.packedGroup 6 0xbda05bc66f1bb102262ac80c6809b19bc026804f036101f603287ce801b06ec0064079837605fa019c4350f0d00b62658b03099e134458b401b805a006c0cb83132512166c2da813a803700b4003801b0112043c0c18e7d003a155c2b880b701a205a47f988b7071a00cc1bc810900f201f45ce8313191d0426003801b021e02240c1801d0aae15c405b80d11fe622dc1c6803306f239f42da810902320c4c51c8a33145628bc08a8a308233280c2838a0713fe281408ac3fb0d59022601682890b6a022203ed2a900f9043e016854c81ef03dc80e8b7881ef0c446c040cf8cee316c1898b72817309cc4c840b7817200b40a48317016e16d44fc40b986420c4c05b85b5126502de016849a816304644a2831512b1029e26684c31749027e497831713f1023e1908313130d01f66d8848080f318e431d8c2e80ef3ff419090cc805b006c016807d016201dc067807880fb00b400d84e7016d01de03c89e5005a006c73e8bf70c62001c32e830700ee14740a083471f6a19ca03bc07913ca00b400d8e7d014d00b603b8079005a006c76c80cf00ee006c01680791db202a420a800713ca2fdc1a38141032609842f883bf0cba0c1c91690f901c6027c359868908b610d49144077805a064c03c82610be2006c1df80070cba00744f2830700fa04ac3178577053e00d41168033082202e406b843124e60d2c0098ae10c0601dc679810f245a48ac87c841901c6023c22d4077800e035c1a58563092e1514312861900ee03dc09f879a80ef0de400392610cbe1e543aa8077028e053c39e85a3153101de1df922f245a47ac8ea83e900ee421205cc02d003601e400e812b0aee279405c84430c0604a40c08e6d053e151457f81a7022904ae03c807d019f27940f840b998de01f603c89e5005a006c00e807d0aee1594780860302520a0a03ec02d00f2006c00e85fd0bc2180c0008283019e12f461e807d0172188409540cf80f217f42e08bf713ca033a08ac6250c4e186408a81cd0a0904a66799326821f051c61140cf82821b8a056d01916e90266189831918b900b603c802d01960334221407d897a001c05c8657019d00b60168079003600740568099097a43bc03e80f70aee1afc2524099825202b403c801b005a279404c82870c0633cc0874099825201e44f29273015a160c0039261005a0fc430180990bfa111c11e40ad805a01e400d89e51fe6029a016c007025201e400d801d025a00b42bb80ad097a152400d80f7027b04fc7bd40ad800e01e400d8129003a00b42bb801f015a04b4087c00700f2006c93989e5045e035c1a585f1077e3f0432e8007060e051c92b91b321f247ac91680ed010a019c1478298805b001c03c8129025a00b425e854900f900b603c812924e6001c09683f113ca498432f87950eaa043c2fe85c10e5200b2096c58b04520b34096412980f2006c09e818702d622fc00d812900f105ae03c813d13ca2fdc16c413d827a31ba0a3c007029e168c737413d803622fc05b8079000e27940bb88b706f204f47318146827b05e4177897e816f05ac053402d805a02dc09e416b93ca01e2094c01d0aee39b40948035081a05ac2904187803a0a0c112414f829e08020c1c29f045204420bbc17700350266087800700fa197c3c987a30e2e060c2d18595013228820c1c10f08ea16bc2f6417786ea050e0a18f7a82d711ec0c383f682cf0ef42be80bd92e6313405e918082530a1c1ca84a50c064de42ac825c8227436c378410f88ee16542d78a4881330cb433c85d30af6449c283407d8a5e1974236807c80f301e414485a3013101f689b839880f301e400d8e7d00f9024e6768327190d01e6089801b01a2024c00380790bbe0c2c2b640798126001c0878f011616044403c8c2315f214a492640c5839a12ca049c0930226006c003801d17ee04a403e8565116e3c041ba83790736060c10483ff022203141dc8315063e2d645ab852516c903160bc865f0f2a1d54062931d27e64a346da40c5854e36542338465018a36aa03ec2890b5e01f45ad8315159504a606580cd069a12da08dc079043a2c0455f40938126006c7f9810f80f2087414485af1595024e5fb801b1fe6024c089801d17ee006c7f985fd0b82043c2f0860304ea497c094812b0172046a095c65704c904a600d84bd09c2046e92b832f025204ac176410f821e0c5408d4141800e07bc0b385af0da205041938a2482cf001c73785af03dd050651f85af198504f600389310b5e25d2094c9df0b5e2b9a08dc007142a16bc5f9411986460c5c55e411380360cec73e8bf7116e3c041bc839b0412078c088811302322b545618667158904660e9832112ae199c4a64113863e0c8c4b089710cce257a088c6571cd1043e0038ad90b5e2772067d0a708760fac1b883aa816f001c05b85af06422d1a05bc9f71442286c1c08118805b001c50e8c24803700b405b802d0dfe043c016865d00361474067401b822200b437f802d016e043c08d865d00363e640ba410f805a02dc094802d022604f437f810f223104f6016865d0a32033e067836a821f00b432e801b019e144c09c8d4b0b4600b40878a6114b2154c8a24139862631ca088c02d0221044e094802d022504a601680b7005a197409c81290a32033c00d4139805a04e488c802d0cba006c31781750cd639b492e85130b42) (ReplayFast.packedGroup 6 0x49c0ad81eb20ca43cc0218ded083a3a34350410d81024192084c3d11e121a4a079c0e30fd2026a078c41d258e012206dc54110d1033621991f0814b3dbc7b88672812f06843cb40718bf247ca01bd1f3006e14fc8d54037a3de00dc87991ab010a01a48f9843704ce036c0dd8071044a4d6c052906501ea17e48f2407180e247cc21b8267019a419407a91e504fe477c163874b0e924d4ca3c9383012e47c41b484190a5607b420084a9231e13ec0e49154812f47cc04b8dcb25fa472204bc415083a025a066c07123e610dc13380db014a1d2c22c8415083210748f88097a3da0db427e4071a3e610dc13380db23ee01c48f280f520ca025c8f8841901e2116204bd1f700e2479407a9065235601a413391f3012e033437d80f1814a1d2a066c07123ca46ac0dd80f520ca47cc21b826701b603342e685d1054e47b4052874b0ed61164299841509f638c2052c267271a1a4a04bd065235602148f98267001a1a7c3494071810a01a48f98267050a17dc11291aa806f47bc01b91f1011646ac07991e500d247cc133807123be09fc2fc822480e347c48d580f323ca03c48f98071283a4194119810d239101c60dd806923e610dc13380db0d3e1a9435480970d021a24125845e806f03cc8f291f3086e099c06d80370d3e1aa497c868900e211640848363082a13f48fb403781e647948f9843704ce00dc30a400980123d1a038c26723e603cc8f2810923ee10dc06d845f0be203c483286ed0ae63b5201bd1ab01e241948f9826701b6000c07991e5019a09fc8ef8071081a00dc12f407181e6479413f91df01e241948f980a50846274c8f6823300e1000e031874b0e8e4e34006800300e90b1e133861523e5099e8f983cb23dd095e0aa915484970a5c0ec423b8e1e2302096c61f016e3df433680890a8a4a441ca812d26f200446e0860306120d4c2fc822313760c845dd412d825a193497f412d8cda187c30b866b0476517c19a8353088e0f2c2fe8587025a0dda11dc01304ce501405d417f82fe094a05bc62f0152497430f80b7252104662b386b7023108a654d8529150d03ae38380ea84230ad430141ff893e0f0c2ba87330d06135201ac03503fd016e02d8208806b00d449d918715a500d6553893b166900c686f8d148017008c01a8031006e19ac336800b02d2084411d85f10452096c033824b00260ce4792834716224e2c12f92e101160c241a78f6704ae4b04130879f26624ca421e894e8497008c01a8037058d08ee125867b049608440118169006a00dc11d8f25058f103c19a83c5066108ee011816904960c241bb825b0c3e185c2c8823a849700dc1144211804605a401b8211061a187c30b866b045219ec1bb85891ab5084601181690176008c0b480370452096c1258211058d092e0118169006e08a412d861f0c2e19ac30193d904be08c414d8335043e0c3c2c6857d055e12e41258b088423187c30b82110b190b1e5f48a29042e31ca0b4c66b1b8202040668b0f02d109963178264840b2e0c1898c6a800b0f340024039840e081401c4005800a01d2110c6190c4e08843b242c385862abc53289430ed22a2a161c08312ee25544b789b11346273c0fc83b5042e472a11dc5f50af608ec556410f821e1c7c5b981f915f50afe46d827c8557017c02c8afe854f107493482a8854310cc20b86fc85334c9497c84a908821efc393428f89ee2612143c0cb05750a0e7378e8884eb0f941e59092846b149411a42658cd6497212ecc85062a2c4a12cc62f050e129404489cb0c4a187c30c86611f79048e09189e703f62b1a128c77116c60c844c7424f84922b4c18a8b6284930c7c20d416588ca190c305414197923e745cf40bd817a37dc0a08d68821f158c08740d7828a1ee41728164815b035c2f74099813202b2090c51f043206b409092e081df03bc073908c847b00dc7e542358a5226b2113c381090901ce57280728187030c956422581da0a6200bcf53002d088646482fc836306b40d8810525c107362f489f3088e186c986408f811e3e7a04fc09f0642073210ec31318fd083e5ae831712d1080610085a713e108064f585b516650276207809c824b04942de41f1862632da0f3c31315c507863178ae083bb2b1c18a8b5680e701cc56441d3884214120e6c313126502c639080b0838f1bac36d41c5804a0fbc03040b98a224a0a02bc057017106e651e8cd10b563302083c10715422a2c25f8a7e832f4b84284410d8082043209ac1970dea04d20cdc19b065e0cb4628419b97d60ca45fe41998af615e48fc41979976343c1938c4483131cd40f0832f17da315205ed2550179061e336860083030dbc0ee86b10a46374a0b4c66f0cda004c4ae816882ff06d40db8249080a0942041c0831d9105e65a083e707b60f8484f41778f560b0c01c416b82d6113c22a8a7282d72a7c2288a6c817b35a469384531a99020e04182350179051e0b59064825b051c096416ba3de0f348f94169885e302201fc6450bca1cb46a74005807e00f400241479ab6051a0a4c0e503b104ee29c813b078e42320a3cfdb1ad505062278d8282773a741e09086825b294c6b3412b86c20d74175834c8253023470a41198c0a121208acdc120c9029e0538b97098e2e62087c9e10e3e07ec55f40a181420362084c0ef087101e621b8078806703b401940c781ca)))) (q (q (ReplayFast.packedGroup 6 0x3487991f30a7e03b40dd800523e200dc1b4802b23da00548fa849f0c661ccc9a986810e9600443af402b800a47c41b491f30a7e03b421e8417005a1164832874b007a4d4c3194015877e003487991f30a7e03b40dd803707d20054372874b00220752013c15523e900460c9802b137900168d591f301da000c89781bb0a7e08548f7800523da1b949c68ded20ca4d4c01e82d2800b000c897801121e6068c002400d800644bc0ce8005800644bc00280fb22aa03f48c7809504750016024802723e6000c8978045000a47d402a836d00da01d4832800d0d261bcc20a86a10ad6047c23f805700be0fcc1d2405784c200dc15c805680eb47cc00291f500da000c897804523de01d408f86c70d1a127c29d84d280eb47bc00291f5093e47cc002805500920db403a841500a611fc1d2824b0006025403c85f30bf247dc8f2870505e2050c6168e57135d01e68f991ef086a00148fa806d01c6000c897804508be1d2c3b1874880eb47cc8f78435000a47d403680e3000644bc022809b0d661a2429d845880db0f248f74055800a47d402491f301c6000c8978045006e47c420c809b0d5e1b1408f805520ca01b41df85ba80db000c897804523e647d48f8841901c6026c35986890866116425f89a523dd01561f1800c800b01b483291f301c6000c8978045012a47bc0a3800500aa1bca036c4bd00920de48f980e3000644bc02983e9235605548aa91ef00da47c41b68075036e011406a86c3082a064203ac53f23e501b621a806501c60114042841906d2026c3bd86af0d561b149a086650d7604746b182c10806129c25585550c1501268f991ed07ae47cc8f68003225e01148f780490d5e1cac9a9841d00ea0d9415485930709009e03691f50be247cc8f791ab01c615040fa80270e9901d621a807480db47bc2f891f3000644bc022843500da47b403ac41d078203ca036c06d006e0fa42dd406d8be247cc83281470d261aa434486fb2355015e83291c923ca08cc9754011806e108c4de80a50a26004202ac6a10ad61e92021d15501f61c9a01ec49f0952095c8fa4033a57a180a016cded053a0a82001c0330a92000a015c4150846033422c40278d021402006c69301ba1e42004c0a70281000e01991f523e600241df853b086e000c0c9800d22aa053483280e9235606ec29387730dca1ba49c686890d26232c22c90f32392105402b92ec801b000c0c991f300120efc8f7802b2355000e8d591f30066002400191f522aa128429d83bf23de12cc14c8a850eba13543a385b50df5000e0dd91f301da10dc01991f50a76009c8f68009077e00dc0a6906500c6000c37d84590be210544de90f3010a00f434980db0d3e0d3c016800c800706ec076874b0e9a000c9c686810d2601ec465814921e60a548e4937923c9009e01991f523e600241df853b086e46ac0219155029a41946f682030d52064c34480270df9010e0dd80ed086e14ec250804300f214c427d8055231e03fc0de87450da6064c344802708b101560828055004e062c22c81cb0e9601f48f59341066604da02ac193034a03c4879404381da1a14347874d0dd211641718193004d00568328f71271a0052015c0ed0a7e0a6437082e2804f00dc20a841d03d643ca00ac69300f643cc97680170f6100268d5802b004e01b40a89155036e0054271803702b6419400491ed0086018c25e81171ee247cc0e48ded040a1a7c35093250cfe01d402a81eb087e34f420a80f9231e04c40438647012e47c42128750812f1aec1b386950e620e141c185d90aa2119c94e82c50f7901d68f691f3012e43ca036c02b02b6419400a800923da064c8f9806d0f2e43ca036cf71034e1d42016c2970576479200ac02b001247b40ad91ab20ca00542f8802d0086039403a86a90d121bec8f94015801247b4015802702b6419402191ab01ca05448aa84f9093a12f408b802d00ea1a7c35093250cfe1f6c37780150202077c2b18ea5070e105424186b723e61e6423880bc805b00ac00491ed039247ca015c00923da47d4112906507ba00b4013802b098a00dc06b806c805b47d4013802b16be009c004802b044a47b48fa906507ba010c18c831f064200b437990f3092e09cca0e91e523be039c13f80750d4e1c3497682a2805719748fa800923da46ac29e81ff23dd002601b805d23de002401991f5093e00aa019c15b20ca46ac0a8915523de47cc25480c6801347bc24e800902b641940a891ab021a4552004c49d23de47d40939065021210548f991ab086a0f44019874b26a64e3400483b6821347bc1e88027006e309c1b691f1021214ac8798733137a069434091ab0326463c0da875f23e5049e02e80370101043606391f2805708141e8810c804f47cc01391f5034207b412f81270055097e8f98027049714ec8fa4225806e0b920f6c03707aa0f8c8f6906500ba02020d0c02703da47cc01b812709ae07ac87980e31baa11ac1df91f508fe47bc1f583f3086a0e5c0a691ab22aa1a8c2a088eb110617c436481a083db049c1df802723ea47cc23f803723de0fac1f9843507260e5c4de814d21e646ac8aa80e30a82128c4418db7150a1b242d581a18e96117a013c027082a0682013d1f3091e47b40e4847f02b641940218ded0d4219fc01391ee83930f640ad9064834347bc24791ed23e611fc01b83c106ca) (q (ReplayFast.packedGroup 6 0xefc00280a5005e13e446a40c985ae0acc0df4037800a009406483ef000b0014948861901e5001630185fd01ea178c15a842101f200dc30180f5056a17f42f184211f021e3c002864d00f20efc2e080a5035e2fdc0178675015603f40a981cf02da006c5eb846904ba003407f85231b9903fe2a9844a81fb180c07a82b50bfa178c210835c81f3180c2fe85e301ea074c15a40058ca6001434b80f38cd618bc24b92910c4a2452078c01b049d03b61fe864d092d02962e280b080db01b445b4019814a0062073c0a50e81039605292f081c702947ba40df814a334a06ec0a50bb1021e1c081fd010e181c30485670eee089a06dc1711a41035e6c28d730a5235ea06ac8490c5a104c4f28c530c3618642a29291007a4b044e583a50a2209b42048c6e819b0334950811a819b19d406685cb0cea02ac0668bf7201e165c5db40c5818a1e72066c63f015702ac06380bd13ca02fc0ee40c797760c4c65640bda01e402200ecc351bbe007454840ab803607040558caf062602f205fc31f03cd02f60558bbd0b6a2812055d2af11e500de32480ab003600dc12840af8c92093a055c60d0cd627bc33985130161029e6f88a9b042e30fa052c01b014a21c44148311104502960528c37014d02960528059014e02ac41d8313110902ae6d680af062602aa057c523106d02ae291887e814b0294053c84d06262272052c62d014a314c3da40a58c5a314c3dd409d9bea085c620409b8036094204bc1d71ad9025610e8b9280db0e6c1c683ed0c5e155c03681768123006c5bd408b83c61df203dc49d059214a403d408783fa0e0416787110e261a4408c407f8626326a008c07f00222e9a03fc1fd00fd013612d804d02d102161148aa881070c84189898880ff07e458f407d86260c6462a407b8a4626fa03cc30104b101d678c908c80e7085c60c40718a3e06ac10c8dc126c20a3c2718c3880db157c2f5405b80362f82018c60f1efa19bc6cb805b04e64a140e5866d164608340188846801719b400586dc80c716fc4fe405980aa0c4c0214055a02e01545e389e500e5015e24683a280ab015480b8e99000e2f2202aca0700aa16d45e4405580aa2f0450385850b3e2f0a02ac5ab140d010e00d8cb900722d6418c8c5880730c143a98412806f08e40e6850a805f18bc0c388bf0a9200bc30b84e90a2e1864948926b007a010c3178036805f145c45f854909d200bc948803d24d6010c2a488bf005e151402a8057280a39a428b84e910ee2c6c27a803911f2016419a8f7d0446096c00d857d1bc90166317862b05b60c1a02bc549117e141427a81751f2101562a484f5117e00e406f80498036348a017c61f03c2156c45f85490c3e00bc01c804309d2145c31786270ff20094057404389d2145c9828902805f00bc24b82070c3e0784058402f8c3e18bc570854909ea155c28b805f00362f5c02c8559117e13a4613801f09ba156c01c8049005e063c021402f8036155c2ad802e8093152427a85570a2e017c00d8bd700b2156445f84e9184e13742ad803900aa00be0b08fef045600bc02440558a2e017c00d80590ab222fc2a484e9184e007c2ab84dd163613d401c862f02ae151c183861f11922f5c1108049005e072c68c4049928616944d140438bae0bfc11582c2807b3dcc2a24039917e145c31780390a8a125c30f86270c32014c29a87f8807322fc397403795c23e42018c12d14d500be04183bd17ae2a2c1da8a64805b2e8c5548b3703f22f4a015c6c101460744087402784ea48fc1e99096803b085c001401580be0e9c27585428023280c0fd8ac4801b4d3c5974005800a125c2a2839b07d21f3400e813f08dd001600e800d000a04f40e1811100a211bc2b8929107d200441598015004e06fc056834d06b9009e0a984b2802b0bfc0d94011800a004407a86028023001409e805108de15c4108400d8bfa00160e1805109c200140488e2d025222f40b9886b028a170a002c015071a0e5409e81c3022205f401c802709c201fc00d8a690022070c01584af17ae00144ec91891cae00c2002c005001a1064882857d21e900465eb81c30ca63ae40158197002100ae0a684b2802306a40084027802a0e3409e807f072a00e453484e10386044401580c50966179c0a68eb9004d00ae0e181110f3a179a013d3110161005600a8051038600bc0488e2d0252211445e8627263e05ca00ac051027a02fa008c16713ae167c4a1400da40e15f4929400594ea167c6c14003a356000c8978037037647cc00680ed0a7e43cc00a91ed000a10544de819303aa1b949a091ef004e010a002c00d21e600440028063022900168f9853f01da00148f8843d0376022c001912f0056067c3a0402b805645540168027a3e647bc01e81470792009a01ec00523e20da49c6935323e603b4001912f0c6600f46b09064805b0034879801523da016404691f30a7e03b40dd800523e2000c89780370dca1d2c0ea81d924ea064c0ca82970156109c8c791e504de09cc0858fef013a397c24c402ba3e614fc07681bb006e01248f2802d0be200ac9a086e510ae0762015c003225e03ec015402d800644bc07d91f30a7e03b400291f1087a00b2024c003225e03ec8f9853f01da00148f8843d00e200b622e874b268200ae39391ee802b004400690f323e614fc00291f1005a0452008d1ef077e) (ReplayFast.packedGroup 6 0x10c41a980c106ee01a429f828b01cd0026018803f0152187c6e085450cde002c0d58159251e056c2b7814d022e23e430b866b0c42006c7e484b50eea324406b8107010e0022005c031007e02a430f862111f24ee4202800b1b824a3c256854500260bfc7a78fb100663ee2009c66d0cd64ef41ae801302be009a005c405277219b430b866b0c42058417f83050036002c3cd8180807f19bc57f8d97035900c633780310cde19b43358193069e4bd41af938b161606c40548271181200fc129817f0612096c19c9329164a019c6668246807f19bc1af866b25ea0d840ac93bd035500c61398031035900ce00d8775172a07f401f402989820092011d1dd1291007e36c82f8801b008400f802300520b2c23e803280030004006407f800202e2038c0011db901ae0008c5280c30004428405f80024972024c00115c100d6000927880670004315402f868e00cc0c48523026900a601080230ac100760008672800f02f4003805f005e00d400e805f1b5a2a0c02f8895060a36b40248061004a0dec23f841500d600a42f8845100e24a2c17d916d00df12a491c4029800e00a42948a8e8053017c0e080c7019a00a201ac0070092017c0358061004a30cc6d6830518560d84940852905261d5c0e08699019a17ec01a401d80920184012837b08fe105402f806b060a0d8403783a300e20abc424820b045e007409191d680e3001c0248061004a48d422784511bb501be02f806b00c200940028849045e000c10b85b71bc5001e02f8c49000d0126030805f000e01ac03780950092099403840498092017c003806b00c20334038c305112a01c4090812b034a18da03dc13b004901be030805f000a4774003806b060a3a84424822f04160074091806f00e23ffc0ad825480df02fc5c9406180be05f402f928f077e02ac0308cfb00de14a4682406f80be001c8728617263101ae987805e80c71674012406186220c645ab405f80362bda024cca706262ed2020c451004900f61bf8024806b30d40028c3a805f2d149a48dad168a361c9508529038100a60028a90804f46241f54007800e0c4c4b1400793060c845ab4001800e009c317800103861844306862d0c0616344754027804e001c0af801b004e0004317862d005e3ebc7b28041048200d413b87eb00520bfc01e8a4e805f12c424e8027000e19c42a5802f02a602d2020cf7f0c2218343168feb0b1a012201ec0011faa3ebc1aa8f3e804f00047cd86031f8617e40008f9b000e18bc308860d0c5a23ac0b7858d0482070c7a64007800e00043014007804e001c308860d0b19001e317862d11d60004338862f007a3eac02081e300be022c1058fa1085e399c00386bc80830104000803d1c5e3d24121816e8083000401e8e2f1f560f9401285731f460fbc1f9806101d2000402f8f4904861754350938300c6399c020899b02f63e9a031c6a50d0200040ae81571d363c9c7678f29033a114c171406180023e6c01ec573007a01842fc8fe707a600941f7806300bf017c0814063848a00047b1862f0c5a3d84020899b1fe205ec73d827d04d6080401a4061807a09140b7403d9c8a17e400086710c5e05bc1208e2303c6040c045820b00be10bc70786bd1c76001e3f5841d000e00f2024c57d17ad00fe53f838114e900be317862d0c62002408387cb03fa044c6e24001803618b40178001049d00be316862f005e251a01ec62f0c5a0632017c3130371009e317862d11d500960128049186e3e3a012c049261e01240128fe91f1d0096013802f004a01bc024862d18a600fa017c0491b5a009435c4027804a009c09c8b8a804f01242c28060804b009c012830c804f012403180050b3201aa012c59f00c5005e00d8649002e009402d80a5015d0096324865117ae005c2cf8a10802f005c32492f70c9219442cf8bd6802f005c324831a802f19240528248801f05ac031400d8cd602ca002c00f00f63a6494c8c39168a00349478305082618642a289cb2522185c01e8025074a3ffc25d8603002e001406a802f03ee009a03dc00f168a00349478305082618642a289cb2522185c01e8025074a3ffc25d860301da0582005c0bb27b2002a019c0eb006e0664311402780f60b2411a89b2804b008c9608abb0112240a007c11b001b180c158800d0c3e07cc0078497004a009c13d842714d5009e24b829f016e205c1558902804b003430c9297001e125c1f4829f0aae08ac05889e5012d003e00685691fb20034013860304e615a42fe855713ca003c0568349261e0092007c00d0c32104c94b89e5261e05740074027801a15a430f862f0c4e186401385fd16ee180c139842b14d64a5c01784ef0a41009e790807e801b01fc05b803d252218bc98780c9001a19ac32492af0165003698792990e8627940588347001a20140c485290a460702006d30f09ee161401989e5068e180c013814f001903268db8494816300bc02c40a593ca024203fc9e51f2101e680a8054806f01fc5d4402781da003414180ed001a169410f402581da0034012821e801b00bc94c800d0a26009c01f400d846229aa002c11b254203cc064803706f2029401786750c5e03d403c8005097a006c64880d902da02c40068c53015613fc2918db281b3001493982b308423e0406c81cf02ae0d72002c0f5000a0fca07ac0f30036176a079d2a10192))) (q (ReplayFast.packedGroup 6 0xfa05ed22701ae48a2052c1f100a900be01780108017002c0528c208173010c84f80c92495018e0318a7080cb00340c2403986260192004c12f0011002e01c800a800b001400440b38072036a04cc039013102c63d68008815b1e9c0044015802a0022055cc1b001102a601c8134814b00e40cd40a38072033a050c03901ed026e01c824c812f17ec00440958b0a0022049c03906f9024692c8008811b3f34004408b9d060022044c7530011021e2788008810b13d40044083a52e002203fc64b001101f6275800880f300e450b40778072266203ac03905f101c601c893480df00e4685406d80723012035c039148901a601c8d1280cf00e4687406580722f9a030c039144d015e01c8c6080a700e418989fa80a309a4004404b89ee0022023c0391ad901169578008806f00e403e402d89de0022015d2990011009601c8346803305f400440118012223491c80ed00120184016804724720014001806702aa056c6e0806522da44d487e80e12372485c07d8045036e0a04008801901b200940714011801201840aa916d2372056c89a8dc121fa0044028802d09c6009c00181db041209844a8821b042600ac01b401981ca039c00c4047801200b40018067002201842778761041648d4130923900f60d940aa815b1b8201448b6913521fa46e410680fb009624e40ed80dc805b0044585801fa61e0022008c0090022001400f802d242e019403a8003001200e40088849000a00b490b82b71a120a42016c01f0482476a00fc00900720184271801f00122124015c0390bfe02c491c4011808e0a24004803923b6011c015908d00c213d405184e3002208fc90b82b7001a14a4016402b801200e403084f509c613bc0aa815b1b8245b48dc802b0432014c0378010808f476c0308261008e485c02b90fd00d242340aa815b22da44d48dc81b706ae204a034c23f00d1015e1308dc1211a08fc02b816f0012018427a84e31d5a021202bc009211a034c353870d047e03bc2f8884902660a9490582811a12000a023c0611f8a011c87e8dc1003a01ac02b807a80d73f14038807a808f002413091db00c2011c0358849056201b40aa815b0c9a02048b69135237248d401080fb127208ac355800324720d9406f406d80120184277908d00d201d4001822b066e01ea035c26123b60194846824300d3002403084ef00a610540e340658072236a030d239018e48f202ec0391f21016e5a9803980720022029c3a304c648d2027c0ab016e2822021c0b9017a429201ac0cd017e035484d402f816a0104536402381da42240768022804f21240044023819a48e200dc0090a2a3a0c94b864f0c96477400d8005068e009a00dc009252e186c28e801b0045009e0138805050607bc2cc814e804f00248ee80788037002400d802700d6145428d80eb0606010c02780090cde47747bc820d006a1d640f181e50c92192c0298279050e1f940a5802e80a71ebc1f9404f801203ac013851b09220c0c0218053084e1ebc065804f02c5014e00480270606146c07584910086477415f827d02c60a1c027c14b07e62172021c009080e030c00491dd00ed00fe9378008804f0024224926f05d20564030401b8b02009c224804f0035009e029806080370174013400981e2002401f805a8013026c01f8313001223e400d8088801301942f88313014a019418980f10122020c05680090b3e01b4054403f8086025c034803f0cd6148c050403f80ca03c4021807f00860c4c04d8095007e024400b850506820a34156808d25fd01fe189808a80d302cc189804381e201fc02180a9001a021c2cf80688087010c0068087010601a4049866b00db01b405b4093801a0292021c09b001a19ac0528093008629ac291800681db032406a908c810b02dc055808481d74a7c26c809a8143001c00e408d811a028206ec0dd0d5503a607491bf01924142074c0d5019a413203bc07700c603140b7402587620092073c3b3004903661d7802481af0f0401240d587960092066c3e5004903261e98024818f0f3c01240c58b4a0092060c5b1004902fe1eb8024817b0f1401240b987be009205ac455004902c61da8024815716a401240078a26001a035c50f000d019605880aa8033019400c405b80d602c402d406b8be2251c03580b50162026c02d80b9007f02a42cf803e8173016c47c866d007e015404a80b700da14a4045406d80da060a05bc5b7004902d6003806b0a4a02ce02a807f91f2026a006c00d0caa4afc058406191aa0092006c0b10c92104c94b866b17ee001403f80b5016e003495780b30cd6018205bc0b10c92138c06280b7046d02d60588649016a4a5a030c061075102de95080b080ff02c43248fcd00fd02d627780b080ff02c492880b10c92104c94b800500fe0e8c059c15f038902c604889e501e102be2278024815b0c4c034401b80364d42055c01b063502a600d8bd6814b006c0dc409780361dc204ac01b109d024e00d8ca08117006c5d7408980363352043c01b19a1020e00d889e80d7006c5f24069803628f201fc01b142100ce2cb80248063020c107402782f20092009c06b000d002e168819b01250026335866d0cde001c01880090c3a4bd41af836127164ef460481ab02b2088a004c2af006219b4003866b032600fc054826f00160024129817f0536088c6048fdf066a) (q (ReplayFast.packedGroup 5 0x1a005c0a301820042003c049000a000c1908076800b007c00a8005001e002c004806d042e15cc003801b001a004c068801700d1006e003800d002601a4117804d0092005e292806e802b0024005808e801f0c6400140058016000c00380050689002e00d805b0006002c00f80248017003c2cc800a801f166400a854f000600640078465006d003e00c8321001e01c403a80d10a5201aa00ac003002a00ac01b401580060af4010400f803a19043d4400b80ca001a001c0070006002c0f48a03013e000c00681850a5a004a005c003000e027c0018055001a061429280128007001c007800b000a2f3403f801f0162000c02a400f801e0154042800f0a920152007c0150189000e0058007001a2f4c001800e802b002c0048007001a00645e9800f8a522e9a005c02301810006006800080130014003c0a1008e167c04c8007008e02842d580a2800f007c04a4001808a028405b802b0002001c050804f0012026c18c800e800f002c000802b000e003e2918074800f002c003800100560c642918bac8017001c00480a4800f02dc000802b0012001c03a852300d5001e003800b013d001e0048001000e022c00a84bd003e003c04a80e900864fcc3ab869900c6026c1ab8096801719ac02f40078036016a000c05d0cd6017c00d808b002a007c00b800b00ba001c0928000804b0c6401c401da1aa007200dc02d00362f64041401d803e00742e48b4b003a009400f8078804b0314011c0890119007600e85d30a0d007600e8217008d007618c801c804300f42a7802902c9007600e8033003a153c15e863d00420b5438c87890046016c232801900e9008e075807d003601d4294854b00b100862e486750b8217f4059401d8b920c6405180050626015a001c093000500560af800280170fbc005401180a60182005c0350171000e055803f0096008c0018155007d000e013803f0096002c05f80ad0042000c0088289000a02ec0c98261102e00741d18263210e05840d3871d21f50046056800b0042000c0028011047a00fc002801500f50046005822f0f61000e008802f045e000a010c0bf001602ec02f400b807e00b405680bf0096056c02080051b8208641d18011001a002c0108b0f015202f2010c03f005a02b405f804b02b601046e0800504320e8c005934903260cac0408021007608b400180a71a4a459c8da90fb23ae06dc88b88ae8017004400680af004a002a020cdc1045e00440018219005f010404e802f016a01cc6bc409d82de35fc10b8c1e808302bc020809d02dd002e00580bc817f030c002849b015a004405f80b512c9030e013809f0062166404740bf8096) (ReplayFast.packedGroup 1 0x48003063200040058051000a00c2000c00b000e0004009801900ea148c2968066800f024404380830c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39406 : (runProg 6 (evenMask 217) (s39406,get4 s39406 0) p39406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h64 h76 h80 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4182 u84 84),Z6700,(R u1 Z3 1)⟩,⟨Z885,(R (R Z5078 u84 84) u90 90),(R (R Z7613 u99 99) u104 104),Z885⟩,⟨Z1893,Z5435,Z1893,Z1893⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z5860,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4388 u93 93),(R Z6832 u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5156 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5537 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6088,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4668,(R Z7004 u104 104),(R u1 Z402 1)⟩,⟨Z1427,Z5246,Z1427,Z1427⟩,⟨Z2330,Z5622,Z2330,Z2330⟩,⟨Z3522,Z6252,Z3522,Z3522⟩⟩,⟨⟨Z626,(R Z4970 u93 93),(R Z7294 u80 80),Z626⟩,⟨Z1729,(R Z5353 u90 90),Z1729,Z1729⟩,⟨Z2632,Z5746,Z2632,Z2632⟩,⟨Z3824,Z6448,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4258 u90 90) u93 93),Z6748,(R u65 Z22 65)⟩,⟨Z941,(R Z5096 u84 84),(R Z7718 u104 104),Z941⟩,⟨Z1955,Z5463,Z1955,Z1955⟩,⟨(R u121 Z2959 121),(R Z5972 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R Z4418 u93 93),Z6859,Z287⟩,⟨Z1200,(R Z5176 u84 84),Z1200,Z1200⟩,⟨(R u47 Z2196 47),(R Z5557 u93 93),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3352,(R Z6132 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z467 76),(R Z4716 u117 117),(R Z7068 u80 80),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5284,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2396,Z5651,Z2396,Z2396⟩,⟨Z3610,(R Z6300 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u30 Z666 30),Z4997,Z7384,(R u30 Z666 30)⟩,⟨Z1758,(R Z5381 u90 90),Z1758,Z1758⟩,⟨(R u52 Z2674 52),Z5773,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3875,Z6502,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u90 90),(R Z6772 u99 99),(R u1 Z38 1)⟩,⟨(R u52 Z983 52),(R Z5115 u84 84),(R Z7778 u99 99),(R u52 Z983 52)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5491,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u57 Z3031 57),(R Z6004 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4528,Z6893,(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),(R Z5196 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,(R Z5575 u93 93),Z2244,Z2244⟩,⟨Z3412,(R Z6176 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z525 76),(R Z4918 u84 84),(R Z7173 u80 80),(R u76 Z525 76)⟩,⟨Z1589,(R (R Z5313 u90 90) u93 93),Z1589,Z1589⟩,⟨Z2472,Z5680,Z2472,Z2472⟩,⟨Z3670,(R Z6336 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5036,(R (R Z7470 u80 80) u99 99),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1819,(R Z5397 u90 90),Z1819,Z1819⟩,⟨Z2825,Z5801,Z2825,Z2825⟩,⟨Z4076,(R Z6548 u28 28),Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z88,Z4350,Z6806,Z88⟩,⟨Z1076,(R (R Z5134 u84 84) u117 117),Z1076,Z1076⟩,⟨Z2056,(R Z5518 u93 93),Z2056,Z2056⟩,⟨Z3107,Z6050,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),Z4616,(R Z6932 u80 80),(R u7 Z337 7)⟩,⟨Z1373,(R Z5226 u93 93),Z1373,Z1373⟩,⟨(R u76 Z2277 76),Z5593,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3469,(R Z6208 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4943 u90 90),(R Z7233 u104 104),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5337 u90 90) u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z5701,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3729,(R Z6382 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),Z7569,(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),(R Z5415 u90 90),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2857,(R Z5828 u117 117),Z2857,Z2857⟩,⟨(R Z4140 u84 84),Z6614,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4190 u90 90),(R Z6716 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R Z7643 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,(R Z5439 u117 117),Z1899,Z1899⟩,⟨(R u57 Z2947 57),(R Z5869 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4393 u93 93),(R (R Z6841 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5160 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z5542 u93 93),Z2164,Z2164⟩,⟨Z3319,Z6108,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z4680 u117 117),(R Z7027 u104 104),(R u65 Z422 65)⟩,⟨(R u30 Z1449 30),Z5253,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2346,Z5631,Z2346,Z2346⟩,⟨Z3547,Z6260,Z3547,Z3547⟩⟩,⟨⟨(R Z646 u93 93),(R Z4974 u93 93),(R (R Z7300 u80 80) u99 99),(R Z646 u93 93)⟩,⟨Z1739,(R Z5357 u90 90),Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z5754,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3835,Z6460,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4263 u90 90),Z6756,(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5103 u84 84) u93 93),(R (R Z7734 u28 28) u99 99),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5472,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z5980,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z293,Z4448,(R Z6868 u99 99),Z293⟩,⟨Z1207,(R Z5182 u84 84),Z1207,Z1207⟩,⟨(R u47 Z2207 47),(R Z5561 u93 93),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3359,Z6140,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z481 76),Z4730,(R Z7073 u80 80),(R u76 Z481 76)⟩,⟨Z1557,Z5290,Z1557,Z1557⟩,⟨(R u47 Z2407 47),Z5663,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3633,(R Z6308 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5014,(R Z7411 u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨Z1762,(R Z5385 u90 90),Z1762,Z1762⟩,⟨(R u52 Z2678 52),Z5786,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3883,Z6512,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4304 u90 90),(R Z6780 u80 80),(R u1 Z42 1)⟩,⟨Z1027,(R Z5122 u84 84),(R Z7787 u104 104),Z1027⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R Z5499 u117 117),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R u121 Z3045 121),Z6014,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,Z6897,(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5201 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z5579 u93 93),Z2250,Z2250⟩,⟨Z3422,Z6184,Z3422,Z3422⟩⟩,⟨⟨Z535,Z4924,Z7182,Z535⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5323 u90 90) u117 117),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z5686,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3690,Z6358,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z742 71),Z5045,(R Z7491 u28 28),(R u71 Z742 71)⟩,⟨Z1823,(R Z5401 u90 90),Z1823,Z1823⟩,⟨Z2830,Z5809,Z2830,Z2830⟩,⟨Z4100,(R Z6556 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4362,Z6810,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5138 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5522 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6060,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4624,(R Z6937 u80 80),(R u7 Z341 7)⟩,⟨Z1379,(R Z5230 u93 93),Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z5597,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3475,(R Z6216 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4947 u90 90),(R (R Z7250 u28 28) u99 99),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5341 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z5705,Z2596,Z2596⟩,⟨Z3752,Z6400,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z847 65),(R Z5066 u84 84),Z7587,(R u65 Z847 65)⟩,⟨Z1859,(R Z5419 u93 93),Z1859,Z1859⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z5832 u117 117),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4156 u84 84),(R (R Z6636 u99 99) u104 104),(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4224,(R Z6726 u104 104),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5086 u84 84) u90 90),(R Z7673 u104 104),Z917⟩,⟨(R Z1922 u117 117),Z5449,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z5956,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4402 u93 93),(R Z6847 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5166 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R Z5549 u93 93),Z2180,Z2180⟩,⟨Z3323,Z6116,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R Z4696 u117 117),(R Z7048 u104 104),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5265,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2382 126),Z5638,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,Z6272,Z3568,Z3568⟩⟩,⟨⟨(R Z651 u93 93),(R Z4978 u93 93),Z7323,(R Z651 u93 93)⟩,⟨Z1746,(R Z5362 u90 90),Z1746,Z1746⟩,⟨(R Z2665 u99 99),Z5759,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3854,Z6472,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4274 u90 90),Z6760,(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R (R Z5107 u84 84) u93 93),(R Z7740 u28 28),(R Z969 u87 87)⟩,⟨Z1977,Z5480,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5988,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z297,Z4478,Z6885,Z297⟩,⟨Z1224,(R Z5186 u84 84),Z1224,Z1224⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5565 u93 93),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3376,Z6148,Z3376,Z3376⟩⟩,⟨⟨(R Z514 u12 12),(R Z4906 u84 84),(R Z7100 u99 99),(R Z514 u12 12)⟩,⟨Z1568,Z5298,Z1568,Z1568⟩,⟨(R u47 Z2423 47),Z5669,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3645,(R Z6316 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5027,(R (R Z7437 u80 80) u99 99),(R (R Z704 u80 80) u94 94)⟩,⟨Z1767,(R Z5389 u90 90),Z1767,Z1767⟩,⟨(R u52 Z2682 52),Z5793,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨(R Z4052 u84 84),Z6520,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4310 u90 90),(R (R Z6788 u80 80) u104 104),(R u65 Z64 65)⟩,⟨Z1044,(R Z5126 u84 84),(R (R Z7823 u99 99) u104 104),Z1044⟩,⟨Z2042,(R Z5510 u93 93),Z2042,Z2042⟩,⟨(R u121 Z3055 121),Z6032,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4592,Z6918,(R u71 Z326 71)⟩,⟨Z1341,(R Z5205 u90 90),Z1341,Z1341⟩,⟨Z2259,(R Z5584 u93 93),Z2259,Z2259⟩,⟨Z3428,Z6192,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z576 76),Z4930,(R (R Z7197 u80 80) u104 104),(R u76 Z576 76)⟩,⟨(R u30 Z1608 30),(R (R Z5328 u90 90) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2512 57),Z5693,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z6366,Z3696,Z3696⟩⟩,⟨⟨Z774,Z5050,(R Z7502 u28 28),Z774⟩,⟨Z1827,(R Z5406 u90 90),Z1827,Z1827⟩,⟨Z2834,Z5815,Z2834,Z2834⟩,⟨(R Z4122 u84 84),Z6580,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4371 u93 93),Z6814,Z141⟩,⟨Z1108,(R Z5143 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5526 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z6070,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),Z6959,(R u71 Z361 71)⟩,⟨Z1387,Z5236,Z1387,Z1387⟩,⟨Z2285,Z5610,Z2285,Z2285⟩,⟨Z3500,(R Z6234 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z606,(R Z4951 u90 90),Z7259,Z606⟩,⟨(R u65 Z1695 65),(R Z5345 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5718,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3757,(R Z6412 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z854 65),(R Z5070 u84 84),(R Z7591 u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5424 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2878,Z5838,Z2878,Z2878⟩,⟨(R Z4164 u84 84),(R Z6654 u104 104),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4244,(R Z6738 u28 28),(R u1 Z18 1)⟩,⟨Z928,(R Z5090 u84 84),(R Z7693 u28 28),Z928⟩,⟨Z1928,Z5457,Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z5964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4412 u93 93),Z6855,Z268⟩,⟨Z1193,(R Z5171 u84 84),Z1193,Z1193⟩,⟨Z2187,(R Z5553 u93 93),Z2187,Z2187⟩,⟨Z3335,Z6124,Z3335,Z3335⟩⟩,⟨⟨Z459,Z4706,(R Z7058 u28 28),Z459⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5275,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2390 126),Z5646,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z6292,Z3574,Z3574⟩⟩,⟨⟨(R u30 Z655 30),Z4986,(R (R Z7355 u28 28) u99 99),(R u30 Z655 30)⟩,⟨Z1753,(R Z5375 u90 90),Z1753,Z1753⟩,⟨(R u52 Z2670 52),Z5768,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3863,Z6492,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u90 90),Z6767,(R u65 Z34 65)⟩,⟨Z976,(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z7749 u28 28) u99 99) u104 104),Z976⟩,⟨(R u7 Z1987 7),(R Z5484 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z5996,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4506,Z6889,(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5191 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2240 u99 99) u111 111),(R Z5570 u93 93),(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3385,Z6168,Z3385,Z3385⟩⟩,⟨⟨Z519,(R Z4913 u84 84),(R (R Z7153 u99 99) u104 104),Z519⟩,⟨Z1578,(R Z5303 u117 117),Z1578,Z1578⟩,⟨Z2454,Z5675,Z2454,Z2454⟩,⟨Z3661,(R Z6328 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R Z5032 u117 117),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u7 Z713 7)⟩,⟨Z1788,(R (R Z5393 u90 90) u117 117),Z1788,Z1788⟩,⟨(R u52 Z2686 52),Z5797,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨(R Z4066 u93 93),(R Z6540 u28 28),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R Z6796 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5130 u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2052,(R Z5514 u93 93),Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z6042 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4602,Z6923,(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1365 u28 28),Z5216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,Z5588,Z2271,Z2271⟩,⟨Z3445,Z6200,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4938 u90 90) u93 93),(R Z7220 u99 99),(R u76 Z586 76)⟩,⟨Z1637,(R (R Z5333 u90 90) u93 93),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z5697,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z6374 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R Z783 u12 12),Z5055,(R (R Z7524 u28 28) u99 99),(R Z783 u12 12)⟩,⟨Z1831,(R Z5411 u90 90),Z1831,Z1831⟩,⟨Z2840,(R Z5819 u117 117),Z2840,Z2840⟩,⟨(R (R Z4128 u84 84) u90 90),Z6600,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4382 u93 93),Z6820,(R Z165 u12 12)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5150 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z5530 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6080,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4648,(R Z6992 u28 28),Z387⟩,⟨Z1391,Z5240,Z1391,Z1391⟩,⟨Z2289,Z5616,Z2289,Z2289⟩,⟨Z3506,Z6242,Z3506,Z3506⟩⟩,⟨⟨Z620,Z4965,(R Z7278 u104 104),Z620⟩,⟨Z1712,(R Z5349 u90 90),Z1712,Z1712⟩,⟨(R u52 Z2619 52),Z5733,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3805,(R Z6424 u99 99),Z3805,Z3805⟩⟩,⟨⟨Z875,(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7598 u99 99),Z875⟩,⟨Z1877,(R Z5430 u93 93),Z1877,Z1877⟩,⟨(R u52 Z2897 52),Z5852,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R Z4171 u84 84),Z6672,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4184 u84 84),Z6713,(R u1 Z4 1)⟩,⟨Z887,(R (R Z5079 u84 84) u90 90),(R Z7614 u99 99),Z887⟩,⟨Z1894,Z5436,Z1894,Z1894⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z5864 u117 117),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z194,(R Z4390 u93 93),Z6833,Z194⟩,⟨(R u7 Z1137 7),(R Z5157 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5538 u93 93) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6100,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4670,(R (R Z7017 u99 99) u104 104),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),Z5248,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u111 111),Z5624,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3524,(R Z6254 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z629,(R Z4971 u93 93),(R Z7295 u80 80),Z629⟩,⟨Z1734,(R Z5354 u90 90),Z1734,Z1734⟩,⟨Z2652,Z5750,Z2652,Z2652⟩,⟨Z3829,Z6452,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4259 u90 90) u93 93),Z6751,(R u65 Z23 65)⟩,⟨Z942,(R Z5097 u84 84),(R Z7723 u104 104),Z942⟩,⟨Z1957,Z5466,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z5974,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,(R Z4420 u93 93),(R Z6863 u99 99),Z288⟩,⟨Z1203,(R Z5178 u84 84),Z1203,Z1203⟩,⟨Z2198,(R Z5558 u93 93),Z2198,Z2198⟩,⟨Z3353,Z6134,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z470 76),(R Z4720 u117 117),(R Z7069 u80 80),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5287,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u47 Z2402 47),Z5652,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3611,(R Z6302 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u30 Z669 30),Z5000,(R Z7388 u104 104),(R u30 Z669 30)⟩,⟨Z1759,(R Z5382 u90 90),Z1759,Z1759⟩,⟨(R u52 Z2675 52),Z5774,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3880,(R Z6506 u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4290 u90 90),Z6773,(R u1 Z39 1)⟩,⟨(R u52 Z986 52),(R Z5118 u84 84),(R Z7781 u99 99),(R u52 Z986 52)⟩,⟨(R u7 Z1996 7),Z5492,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6008,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R Z6894 u99 99),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5198 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5576 u93 93),Z2245,Z2245⟩,⟨Z3413,Z6178,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z526 76),(R Z4919 u84 84),Z7175,(R u76 Z526 76)⟩,⟨Z1598,(R Z5315 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z5681,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3672,(R Z6348 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),Z5037,(R (R Z7474 u80 80) u104 104),(R u7 Z722 7)⟩,⟨Z1820,(R Z5398 u90 90),Z1820,Z1820⟩,⟨Z2826,Z5802,Z2826,Z2826⟩,⟨Z4082,(R (R Z6550 u28 28) u104 104),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,Z6807,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5135 u84 84),Z1077,Z1077⟩,⟨Z2083,(R Z5519 u93 93),Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),Z6052,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4618,(R Z6933 u80 80),(R u7 Z338 7)⟩,⟨Z1375,(R Z5227 u93 93),Z1375,Z1375⟩,⟨(R u76 Z2278 76),(R Z5594 u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3470,Z6210,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4944 u90 90),(R Z7243 u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨Z1659,(R (R Z5338 u90 90) u93 93),Z1659,Z1659⟩,⟨Z2560,(R Z5702 u117 117),Z2560,Z2560⟩,⟨Z3732,(R Z6384 u104 104),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),(R Z5061 u84 84),Z7572,(R u65 Z840 65)⟩,⟨Z1836,(R Z5416 u90 90),Z1836,Z1836⟩,⟨Z2859,Z5829,Z2859,Z2859⟩,⟨(R Z4144 u84 84),Z6628,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4192 u90 90),Z6718,(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z7647 u28 28) u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5444,Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5871 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4394 u93 93),(R Z6842 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5163 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z5544 u93 93),Z2171,Z2171⟩,⟨Z3320,(R Z6110 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),Z4684,Z7037,(R u65 Z424 65)⟩,⟨(R u30 Z1450 30),Z5255,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2347 u111 111),Z5632,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3548,Z6262,Z3548,Z3548⟩⟩,⟨⟨Z647,(R (R Z4975 u93 93) u117 117),(R Z7303 u80 80),Z647⟩,⟨Z1740,(R Z5358 u90 90),Z1740,Z1740⟩,⟨(R (R Z2662 u99 99) u116 116),Z5755,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3837,Z6464,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4264 u90 90),(R Z6757 u99 99),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5104 u84 84) u93 93),(R Z7735 u28 28),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5473,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2964 121),Z5982,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z294,Z4452,(R Z6869 u104 104),Z294⟩,⟨Z1208,(R (R Z5183 u84 84) u117 117),Z1208,Z1208⟩,⟨Z2209,(R (R Z5562 u93 93) u117 117),Z2209,Z2209⟩,⟨Z3372,(R Z6142 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z491 u90 90),Z4732,(R (R Z7075 u80 80) u99 99),(R Z491 u90 90)⟩,⟨Z1558,Z5291,Z1558,Z1558⟩,⟨(R u47 Z2408 47),Z5665,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3635,(R (R Z6310 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5015,(R (R Z7413 u28 28) u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨Z1763,(R (R Z5386 u90 90) u117 117),Z1763,Z1763⟩,⟨(R u52 Z2679 52),Z5789,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3899,(R Z6514 u104 104),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4306 u90 90),(R (R Z6783 u28 28) u80 80),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5123 u84 84) u117 117),(R (R Z7798 u99 99) u104 104),Z1032⟩,⟨Z2035,Z5502,Z2035,Z2035⟩,⟨(R u121 Z3046 121),Z6016,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,Z6900,(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5202 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,(R Z5580 u93 93),Z2253,Z2253⟩,⟨Z3424,Z6186,Z3424,Z3424⟩⟩,⟨⟨Z545,Z4927,(R Z7183 u104 104),Z545⟩,⟨(R Z1604 u87 87),(R Z5324 u90 90),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5688,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3691,Z6360,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R Z5047 u117 117),(R Z7494 u99 99),(R u71 Z745 71)⟩,⟨(R u52 Z1824 52),(R Z5402 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2831,Z5810,Z2831,Z2831⟩,⟨Z4104,(R Z6568 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R Z6811 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5140 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z5523 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6062 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4630,(R (R Z6939 u80 80) u99 99),(R u7 Z342 7)⟩,⟨Z1381,(R Z5232 u93 93),Z1381,Z1381⟩,⟨Z2282,Z5601,Z2282,Z2282⟩,⟨Z3489,Z6218,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4948 u90 90) u117 117),(R Z7251 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1675 1),(R Z5342 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5706,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3753,Z6404,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u84 84),(R Z7588 u28 28),(R u65 Z849 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5420 u93 93),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2875 u87 87) u117 117),(R Z5834 u117 117),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩,⟨(R Z4158 u84 84),(R Z6638 u99 99),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4230,Z6731,(R u1 Z15 1)⟩,⟨Z919,(R (R Z5087 u84 84) u90 90),Z7674,Z919⟩,⟨(R Z1923 u117 117),Z5452,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),Z5958,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4404 u93 93),(R Z6849 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5167 u84 84),Z1182,Z1182⟩,⟨Z2183,(R Z5550 u93 93),Z2183,Z2183⟩,⟨Z3324,Z6118,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),Z4700,Z7054,(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5266,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2384 126),Z5642,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,(R Z6276 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z652,Z4979,(R Z7325 u99 99),Z652⟩,⟨Z1749,(R Z5365 u90 90),Z1749,Z1749⟩,⟨(R u52 Z2667 52),Z5760,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3858,(R Z6476 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4276 u90 90),(R Z6764 u80 80),(R u65 Z31 65)⟩,⟨Z971,(R (R Z5108 u84 84) u93 93),(R (R Z7741 u28 28) u99 99),Z971⟩,⟨(R u7 Z1981 7),Z5481,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z5990 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z298,Z4484,(R Z6886 u80 80),Z298⟩,⟨Z1228,(R (R Z5187 u84 84) u117 117),Z1228,Z1228⟩,⟨(R (R Z2237 u99 99) u111 111),(R Z5567 u93 93),(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3380,(R Z6150 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4907 u84 84) u93 93),(R (R Z7130 u28 28) u99 99),(R Z515 u12 12)⟩,⟨Z1571,Z5300,Z1571,Z1571⟩,⟨(R u47 Z2425 47),Z5670,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3647,(R Z6318 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z705,Z5028,(R (R Z7444 u28 28) u80 80),Z705⟩,⟨Z1770,(R Z5390 u90 90),Z1770,Z1770⟩,⟨(R u52 Z2683 52),Z5794,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨(R Z4058 u90 90),Z6532,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4314 u93 93),Z6793,(R u65 Z65 65)⟩,⟨Z1046,(R Z5127 u84 84),(R (R Z7826 u99 99) u104 104),Z1046⟩,⟨Z2044,(R Z5511 u93 93),Z2044,Z2044⟩,⟨(R u121 Z3056 121),Z6034,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4594,Z6919,(R u71 Z327 71)⟩,⟨Z1358,(R Z5206 u90 90),Z1358,Z1358⟩,⟨(R Z2264 u12 12),(R Z5585 u93 93),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3430,(R Z6194 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z580 76),Z4931,(R Z7210 u104 104),(R u76 Z580 76)⟩,⟨(R u30 Z1609 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2518 57),(R Z5694 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,Z6368,Z3707,Z3707⟩⟩,⟨⟨(R Z779 u12 12),(R Z5051 u117 117),(R Z7512 u28 28),(R Z779 u12 12)⟩,⟨(R u52 Z1828 52),(R Z5407 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2836,Z5816,Z2836,Z2836⟩,⟨(R Z4123 u84 84),(R Z6584 u104 104),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4372 u93 93),Z6817,(R Z162 u12 12)⟩,⟨Z1114,(R Z5145 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2121 121),(R Z5527 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6072,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4640,(R Z6961 u28 28),(R u71 Z363 71)⟩,⟨Z1388,Z5237,Z1388,Z1388⟩,⟨(R u76 Z2286 76),(R Z5613 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3501,(R Z6236 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z609,Z4959,(R Z7260 u104 104),Z609⟩,⟨(R u65 Z1703 65),(R Z5346 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z5723,Z2613,Z2613⟩,⟨Z3763,Z6416,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z856 65),(R Z5071 u84 84),(R (R Z7592 u28 28) u104 104),(R u65 Z856 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5425 u93 93),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u52 Z2884 52),Z5841,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4166 u84 84),(R Z6656 u104 104),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,Z6740,(R u65 Z19 65)⟩,⟨Z932,(R Z5091 u84 84),(R Z7700 u104 104),Z932⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z5966,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R Z4414 u93 93),(R Z6856 u99 99),Z269⟩,⟨Z1195,(R Z5172 u84 84),Z1195,Z1195⟩,⟨Z2188,(R Z5554 u93 93),Z2188,Z2188⟩,⟨Z3337,Z6126,Z3337,Z3337⟩⟩,⟨⟨Z460,Z4707,Z7059,Z460⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5277,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5647 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,(R Z6294 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z657,(R Z4987 u117 117),(R Z7365 u104 104),Z657⟩,⟨Z1754,(R Z5377 u90 90),Z1754,Z1754⟩,⟨(R u52 Z2671 52),Z5769,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3864,(R Z6494 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R Z4283 u90 90),(R Z6769 u28 28),Z35⟩,⟨(R u52 Z977 52),(R (R Z5112 u84 84) u93 93),(R (R Z7750 u28 28) u99 99),(R u52 Z977 52)⟩,⟨(R u7 Z1990 7),Z5485,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z5998,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4508,Z6890,(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5192 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5571 u93 93),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3386,Z6170,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z520 76),(R Z4914 u84 84),(R Z7158 u104 104),(R u76 Z520 76)⟩,⟨Z1579,Z5305,Z1579,Z1579⟩,⟨(R u47 Z2459 47),Z5677,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3663,(R (R Z6330 u80 80) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5033,(R (R Z7456 u80 80) u104 104),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1790,(R Z5394 u90 90),Z1790,Z1790⟩,⟨Z2735,(R Z5798 u117 117),Z2735,Z2735⟩,⟨(R Z4067 u93 93),(R (R Z6542 u28 28) u99 99),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,Z6797,(R u65 Z69 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5131 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2053,(R Z5515 u93 93),Z2053,Z2053⟩,⟨(R u121 Z3060 121),(R Z6044 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z334,Z4603,(R Z6925 u99 99),Z334⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨(R u76 Z2272 76),Z5590,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3446,Z6202,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),(R Z4939 u90 90),Z7223,(R u76 Z587 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5334 u90 90) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5698 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R Z6376 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z811,(R (R Z5057 u84 84) u90 90),(R (R Z7526 u28 28) u104 104),Z811⟩,⟨(R u52 Z1832 52),(R (R Z5412 u90 90) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2849,Z5820,Z2849,Z2849⟩,⟨(R Z4132 u84 84),(R Z6604 u99 99),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4384 u93 93),(R Z6822 u99 99),(R Z166 u12 12)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5151 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z5531 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,(R Z6082 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R Z6993 u28 28),(R u1 Z389 1)⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨Z2295,Z5617,Z2295,Z2295⟩,⟨Z3517,Z6244,Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4966 u93 93),Z7279,Z621⟩,⟨Z1723,(R Z5350 u90 90),Z1723,Z1723⟩,⟨(R u52 Z2620 52),Z5736,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3806,Z6428,Z3806,Z3806⟩⟩,⟨⟨Z877,(R (R Z5075 u84 84) u90 90),Z7599,Z877⟩,⟨Z1879,Z5431,Z1879,Z1879⟩,⟨(R (R Z2902 u54 54) u64 64),Z5854,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4172 u84 84),(R Z6674 u104 104),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4186 u84 84),Z6714,(R u1 Z5 1)⟩,⟨Z897,(R (R Z5080 u84 84) u90 90),Z7622,Z897⟩,⟨Z1895,Z5437,Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z5866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4391 u93 93),(R Z6839 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5158 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5540 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z6102,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4672,(R Z7021 u99 99),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z5251,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2344 u111 111),Z5625,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3545,(R Z6256 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z632,(R Z4972 u93 93),(R (R Z7297 u28 28) u80 80),Z632⟩,⟨Z1735,(R Z5355 u90 90),Z1735,Z1735⟩,⟨Z2657,Z5752,Z2657,Z2657⟩,⟨Z3830,(R Z6454 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4260 u90 90) u93 93),Z6752,(R u65 Z24 65)⟩,⟨Z943,(R Z5101 u84 84),(R Z7726 u104 104),Z943⟩,⟨Z1959,Z5467,Z1959,Z1959⟩,⟨(R u121 Z2961 121),Z5976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,Z4422,(R (R Z6864 u99 99) u104 104),Z289⟩,⟨Z1205,(R Z5180 u84 84),Z1205,Z1205⟩,⟨(R u47 Z2200 47),(R Z5559 u93 93),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3355,Z6136,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z477 76),Z4724,(R Z7070 u80 80),(R u76 Z477 76)⟩,⟨Z1553,(R Z5288 u117 117),Z1553,Z1553⟩,⟨(R u47 Z2404 47),Z5656,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3613,(R Z6304 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z683,Z5005,(R Z7398 u80 80),Z683⟩,⟨Z1760,(R Z5383 u90 90),Z1760,Z1760⟩,⟨(R u52 Z2676 52),Z5777,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3881,(R Z6508 u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u90 90),(R Z6774 u104 104),(R u1 Z40 1)⟩,⟨(R u52 Z989 52),(R Z5120 u84 84),(R Z7782 u104 104),(R u52 Z989 52)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5493,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u57 Z3033 57),(R Z6010 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4554,Z6895,(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R Z5199 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,(R (R Z5577 u93 93) u117 117),Z2247,Z2247⟩,⟨Z3415,Z6180,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z529 76),(R Z4921 u90 90),Z7179,(R u76 Z529 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5318 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5682,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3675,Z6352,Z3675,Z3675⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5041,(R (R Z7479 u80 80) u104 104),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u52 Z1821 52),(R (R Z5399 u90 90) u117 117),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2827,Z5805,Z2827,Z2827⟩,⟨Z4086,(R (R Z6552 u28 28) u104 104),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4356 u117 117),(R Z6808 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5136 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2086 57),(R Z5520 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6056,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4620,(R Z6934 u80 80),(R u7 Z339 7)⟩,⟨Z1376,(R Z5228 u93 93),Z1376,Z1376⟩,⟨Z2279,Z5595,Z2279,Z2279⟩,⟨Z3471,Z6212,Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4945 u90 90),Z7244,(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5339 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2576 52),(R Z5703 u117 117),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3733,Z6386,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),(R Z5064 u84 84),(R Z7578 u28 28),(R u65 Z843 65)⟩,⟨(R u52 Z1837 52),(R Z5417 u90 90),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2868,Z5830,Z2868,Z2868⟩,⟨(R Z4150 u84 84),(R Z6632 u99 99),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4200 u93 93),(R Z6724 u99 99),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7648 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5447,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),Z5872,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4396 u93 93),(R (R Z6843 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5164 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,(R (R Z5547 u93 93) u117 117),Z2173,Z2173⟩,⟨Z3321,(R Z6112 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R Z7046 u99 99),(R u65 Z427 65)⟩,⟨(R u30 Z1455 30),Z5256,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2377 126),Z5636,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,Z6264,Z3550,Z3550⟩⟩,⟨⟨(R Z649 u93 93),(R Z4976 u93 93),Z7320,(R Z649 u93 93)⟩,⟨Z1741,(R Z5360 u90 90),Z1741,Z1741⟩,⟨(R (R Z2663 u99 99) u116 116),Z5756,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3839,(R Z6466 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4266 u90 90),Z6758,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z7736 u28 28) u104 104),(R Z967 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5474,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5984,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z295,Z4464,(R Z6874 u104 104),Z295⟩,⟨Z1222,(R Z5184 u84 84),Z1222,Z1222⟩,⟨Z2213,(R Z5563 u93 93),Z2213,Z2213⟩,⟨Z3373,(R Z6144 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4904 u84 84),(R Z7078 u80 80),Z493⟩,⟨Z1560,Z5292,Z1560,Z1560⟩,⟨(R u47 Z2413 47),Z5666,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3642,(R (R Z6312 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5021,(R (R Z7416 u80 80) u99 99),(R (R Z702 u80 80) u94 94)⟩,⟨Z1764,(R Z5387 u90 90),Z1764,Z1764⟩,⟨(R u52 Z2680 52),Z5791,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨(R Z3903 u84 84),(R Z6516 u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4307 u90 90),(R (R Z6786 u80 80) u99 99),(R u65 Z62 65)⟩,⟨Z1038,(R Z5124 u84 84),(R Z7799 u99 99),Z1038⟩,⟨Z2036,(R Z5505 u117 117),Z2036,Z2036⟩,⟨(R u121 Z3047 121),Z6028,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4584,Z6901,(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z5203 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2254,(R (R Z5581 u93 93) u117 117),Z2254,Z2254⟩,⟨Z3425,Z6188,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),Z4928,(R Z7190 u80 80),(R u76 Z574 76)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5326 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2507,Z5691,Z2507,Z2507⟩,⟨Z3692,(R Z6362 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z748 71),Z5048,(R Z7496 u104 104),(R u71 Z748 71)⟩,⟨Z1825,(R Z5403 u90 90),Z1825,Z1825⟩,⟨Z2832,(R Z5812 u117 117),Z2832,Z2832⟩,⟨Z4114,Z6572,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4366,Z6812,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5141 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z5524 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6064 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4631,(R Z6940 u80 80),(R u7 Z343 7)⟩,⟨Z1384,(R Z5233 u93 93),Z1384,Z1384⟩,⟨(R u76 Z2283 76),Z5607,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3495,Z6220,Z3495,Z3495⟩⟩,⟨⟨Z599,(R Z4949 u90 90),(R (R Z7252 u28 28) u104 104),Z599⟩,⟨(R u65 Z1692 65),(R Z5343 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z5707,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3754,Z6408,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z851 65),(R Z5068 u84 84),(R Z7589 u28 28),(R u65 Z851 65)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5422 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2876 u87 87),Z5836,(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R Z4160 u84 84),(R Z6640 u99 99),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,Z6732,(R u1 Z16 1)⟩,⟨Z922,(R (R Z5088 u84 84) u93 93),(R Z7678 u104 104),Z922⟩,⟨Z1924,Z5453,Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z5960,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R (R Z4406 u93 93) u117 117),Z6850,Z247⟩,⟨Z1187,(R (R Z5168 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2185,(R Z5551 u93 93),Z2185,Z2185⟩,⟨Z3326,Z6120,Z3326,Z3326⟩⟩,⟨⟨Z436,Z4702,Z7055,Z436⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5268,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5643 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,Z6278,Z3570,Z3570⟩⟩,⟨⟨Z653,Z4981,Z7326,Z653⟩,⟨Z1750,(R Z5371 u90 90),Z1750,Z1750⟩,⟨(R u52 Z2668 52),Z5761,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3859,Z6478,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4278 u90 90),Z6765,(R u65 Z32 65)⟩,⟨Z973,(R (R Z5109 u84 84) u93 93),(R (R Z7743 u28 28) u104 104),Z973⟩,⟨(R u7 Z1984 7),Z5482,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R Z5992 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4496,Z6887,(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5189 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2238 u111 111),(R (R Z5568 u93 93) u117 117),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3382,(R Z6152 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z517 u12 12),(R Z4908 u84 84),(R (R Z7132 u28 28) u104 104),(R Z517 u12 12)⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨(R u47 Z2426 47),Z5672,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3649,(R (R Z6324 u80 80) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),Z5029,(R (R Z7445 u28 28) u80 80),(R u7 Z707 7)⟩,⟨Z1773,(R Z5391 u90 90),Z1773,Z1773⟩,⟨(R u52 Z2684 52),Z5795,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨(R Z4059 u90 90),(R Z6536 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4316 u93 93),Z6794,(R u65 Z66 65)⟩,⟨Z1047,(R Z5128 u84 84),Z1047,Z1047⟩,⟨Z2047,(R Z5512 u93 93),Z2047,Z2047⟩,⟨(R u121 Z3057 121),Z6036,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4595,Z6920,(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5207 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),(R Z5586 u93 93),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3441,(R Z6196 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z581 76),Z4935,(R Z7217 u28 28),(R u76 Z581 76)⟩,⟨Z1614,(R (R Z5331 u90 90) u93 93),Z1614,Z1614⟩,⟨(R u57 Z2525 57),Z5695,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3708,Z6370,Z3708,Z3708⟩⟩,⟨⟨(R Z780 u12 12),(R Z5053 u117 117),(R Z7522 u28 28),(R Z780 u12 12)⟩,⟨Z1829,(R Z5409 u90 90),Z1829,Z1829⟩,⟨Z2837,Z5817,Z2837,Z2837⟩,⟨(R Z4124 u84 84),Z6586,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4374 u93 93),Z6818,(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5146 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5528 u93 93) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R Z6074 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),Z4644,Z6970,(R u71 Z366 71)⟩,⟨Z1389,Z5238,Z1389,Z1389⟩,⟨(R u76 Z2287 76),Z5614,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,Z6238,Z3503,Z3503⟩⟩,⟨⟨Z615,Z4960,Z7261,Z615⟩,⟨(R u65 Z1704 65),(R Z5347 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2616 52),Z5725,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3780,Z6420,Z3780,Z3780⟩⟩,⟨⟨Z859,(R Z5072 u84 84),(R Z7593 u28 28),Z859⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5426 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 Z2885 52),Z5844,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4168 u84 84),Z6658,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4254 u90 90),(R Z6741 u99 99),(R u65 Z20 65)⟩,⟨Z938,(R Z5092 u84 84),(R (R Z7713 u99 99) u104 104),Z938⟩,⟨Z1937,(R Z5460 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z5968,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4415 u93 93),Z6857,Z270⟩,⟨Z1197,(R Z5173 u84 84),Z1197,Z1197⟩,⟨Z2189,(R (R Z5555 u93 93) u117 117),Z2189,Z2189⟩,⟨Z3339,Z6128,Z3339,Z3339⟩⟩,⟨⟨(R Z461 u12 12),Z4708,(R Z7061 u99 99),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5278,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2393 126),(R Z5648 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3608,(R Z6296 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z663,Z4990,(R (R Z7378 u99 99) u104 104),Z663⟩,⟨Z1755,(R Z5379 u90 90),Z1755,Z1755⟩,⟨(R u52 Z2672 52),Z5771,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3866,(R Z6496 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4284 u90 90),Z6770,(R u1 Z36 1)⟩,⟨(R u52 Z980 52),(R (R Z5113 u84 84) u93 93),(R (R Z7759 u28 28) u104 104),(R u52 Z980 52)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5487,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u57 Z3029 57),Z6000,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4510,(R Z6891 u28 28),(R u7 Z311 7)⟩,⟨(R u57 Z1239 57),(R (R Z5194 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z5572 u93 93),Z2242,Z2242⟩,⟨Z3388,Z6172,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z522 76),(R Z4915 u84 84),Z7159,(R u76 Z522 76)⟩,⟨Z1585,(R Z5307 u117 117),Z1585,Z1585⟩,⟨(R u47 Z2461 47),Z5678,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3665,(R (R Z6332 u80 80) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),Z5034,(R Z7457 u80 80),(R u7 Z716 7)⟩,⟨Z1791,(R Z5395 u90 90),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z5799,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4068 u93 93),(R (R Z6544 u28 28) u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4338,(R Z6799 u99 99),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5132 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2054,(R Z5516 u93 93),Z2054,Z2054⟩,⟨Z3071,Z6046,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),Z4604,(R Z6927 u104 104),(R u7 Z335 7)⟩,⟨Z1369,(R Z5222 u93 93),Z1369,Z1369⟩,⟨(R u76 Z2275 76),Z5591,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3447,Z6204,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z588 76),(R Z4940 u90 90),(R Z7231 u99 99),(R u76 Z588 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5335 u90 90) u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5699,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3725,Z6378,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),(R Z5058 u84 84),(R (R Z7547 u99 99) u104 104),(R u1 Z814 1)⟩,⟨Z1833,(R (R Z5413 u90 90) u117 117),Z1833,Z1833⟩,⟨Z2850,Z5822,Z2850,Z2850⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z6610 u104 104),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4386 u93 93),Z6823,(R u76 Z182 76)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5152 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2131,(R Z5533 u93 93),Z2131,Z2131⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6084 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4656,(R (R Z6996 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1393,(R Z5243 u117 117),Z1393,Z1393⟩,⟨(R u47 Z2310 47),Z5618,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3519,Z6246,Z3519,Z3519⟩⟩,⟨⟨Z623,(R Z4967 u93 93),(R Z7283 u104 104),Z623⟩,⟨Z1724,(R Z5351 u90 90),Z1724,Z1724⟩,⟨(R u52 Z2623 52),Z5741,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3818,(R Z6432 u104 104),Z3818,Z3818⟩⟩,⟨⟨Z879,(R (R Z5076 u84 84) u90 90),Z7604,Z879⟩,⟨Z1885,Z5432,Z1885,Z1885⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z5855,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z6676 u104 104),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4188 u84 84),Z6715,(R u1 Z6 1)⟩,⟨Z909,(R (R Z5081 u84 84) u90 90),(R Z7626 u104 104),Z909⟩,⟨Z1897,Z5438,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z5868,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4392 u93 93),(R Z6840 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5159 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5541 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z6104,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4676,(R Z7022 u104 104),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5252,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u111 111),(R Z5628 u117 117),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3546,Z6258,Z3546,Z3546⟩⟩,⟨⟨Z638,(R Z4973 u93 93),(R Z7298 u80 80),Z638⟩,⟨Z1736,(R Z5356 u90 90),Z1736,Z1736⟩,⟨(R (R Z2660 u99 99) u116 116),Z5753,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3833,(R Z6456 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4262 u90 90),Z6755,(R u65 Z25 65)⟩,⟨Z958,(R (R Z5102 u84 84) u93 93),(R Z7733 u28 28),Z958⟩,⟨Z1968,Z5471,Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z5978,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,Z4440,(R Z6865 u99 99),Z290⟩,⟨Z1206,(R Z5181 u84 84),Z1206,Z1206⟩,⟨Z2204,(R Z5560 u93 93),Z2204,Z2204⟩,⟨Z3357,Z6138,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z479 76),Z4728,(R (R Z7072 u28 28) u80 80),(R u76 Z479 76)⟩,⟨Z1554,Z5289,Z1554,Z1554⟩,⟨(R u47 Z2406 47),Z5661,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3620,(R Z6306 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z696,Z5007,(R (R Z7401 u28 28) u80 80),Z696⟩,⟨Z1761,(R Z5384 u90 90),Z1761,Z1761⟩,⟨(R u52 Z2677 52),Z5782,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3882,Z6510,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u90 90) u117 117),(R Z6779 u80 80),(R u1 Z41 1)⟩,⟨Z1023,(R Z5121 u84 84),Z7783,Z1023⟩,⟨(R u71 Z2019 71),Z5498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z6012 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R Z6896 u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5200 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z5578 u93 93),Z2248,Z2248⟩,⟨Z3420,Z6182,Z3420,Z3420⟩⟩,⟨⟨Z531,(R Z4923 u93 93),(R Z7181 u99 99),Z531⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5321 u90 90),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),Z5685,(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,⟨Z3689,Z6356,Z3689,Z3689⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5042,Z7490,(R u47 (R u7 Z725 7) 47)⟩,⟨Z1822,(R Z5400 u90 90),Z1822,Z1822⟩,⟨Z2828,Z5806,Z2828,Z2828⟩,⟨Z4092,(R Z6554 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4360,Z6809,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5137 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5521 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),Z6058,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4622,(R (R Z6936 u28 28) u80 80),(R u7 Z340 7)⟩,⟨Z1378,(R Z5229 u93 93),Z1378,Z1378⟩,⟨Z2280,Z5596,Z2280,Z2280⟩,⟨Z3472,(R Z6214 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z596 76),(R Z4946 u90 90),(R Z7249 u28 28),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R Z5340 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5704 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,Z6388,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z845 65),(R Z5065 u84 84),(R Z7581 u99 99),(R u65 Z845 65)⟩,⟨(R u52 Z1838 52),(R Z5418 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2873 u87 87) u117 117),Z5831,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨(R Z4154 u84 84),(R (R Z6634 u99 99) u104 104),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4221,Z6725,(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5085 u84 84) u90 90),(R (R Z7668 u99 99) u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z5448,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),Z5954,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4400 u93 93),(R Z6844 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5165 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z5548 u93 93),Z2177,Z2177⟩,⟨Z3322,Z6114,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),Z4692,Z7047,(R u65 Z428 65)⟩,⟨Z1461,Z5263,Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z5637,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3551,(R Z6268 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R Z650 u93 93),(R Z4977 u93 93),(R Z7322 u28 28),(R Z650 u93 93)⟩,⟨Z1744,(R Z5361 u90 90),Z1744,Z1744⟩,⟨(R (R Z2664 u99 99) u116 116),Z5758,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3840,(R Z6468 u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4272 u90 90),(R Z6759 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5106 u84 84) u93 93),(R Z7737 u28 28),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5478,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5986,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,Z4467,Z6884,Z296⟩,⟨Z1223,(R Z5185 u84 84),Z1223,Z1223⟩,⟨Z2219,(R Z5564 u93 93),Z2219,Z2219⟩,⟨Z3375,Z6146,Z3375,Z3375⟩⟩,⟨⟨Z512,(R (R Z4905 u84 84) u90 90),(R Z7097 u28 28),Z512⟩,⟨Z1566,Z5296,Z1566,Z1566⟩,⟨(R u47 Z2418 47),Z5667,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3644,(R Z6314 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R Z703 u94 94),Z5022,(R Z7430 u80 80),(R Z703 u94 94)⟩,⟨Z1766,(R Z5388 u90 90),Z1766,Z1766⟩,⟨(R u52 Z2681 52),(R Z5792 u117 117),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3947,Z6518,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4308 u90 90),(R Z6787 u80 80),(R u65 Z63 65)⟩,⟨Z1041,(R Z5125 u84 84),(R Z7822 u99 99),Z1041⟩,⟨Z2041,(R Z5509 u93 93),Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z6030,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4590,(R Z6912 u104 104),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5204 u90 90) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2256,(R (R Z5583 u93 93) u117 117),Z2256,Z2256⟩,⟨Z3427,Z6190,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z575 76),Z4929,(R Z7191 u80 80),(R u76 Z575 76)⟩,⟨Z1606,(R (R Z5327 u90 90) u93 93),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z5692,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3694,(R Z6364 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5049,Z7501,(R (R Z754 u80 80) u111 111)⟩,⟨(R u52 Z1826 52),(R Z5405 u90 90),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2833,Z5814,Z2833,Z2833⟩,⟨(R Z4121 u84 84),(R Z6576 u99 99),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4370 u93 93),(R Z6813 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5142 u84 84),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z5525 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6068,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4632,(R Z6942 u80 80),(R u7 Z344 7)⟩,⟨Z1386,(R Z5234 u93 93),Z1386,Z1386⟩,⟨(R u76 Z2284 76),Z5608,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3498,Z6232,Z3498,Z3498⟩⟩,⟨⟨Z605,(R Z4950 u90 90),(R Z7258 u99 99),Z605⟩,⟨(R u65 Z1694 65),(R Z5344 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z5717,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3756,(R Z6410 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5069 u84 84) u117 117),(R (R Z7590 u28 28) u99 99),(R u65 Z853 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5423 u93 93),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2877 u87 87) u117 117),Z5837,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨(R Z4162 u84 84),(R Z6652 u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R Z6733 u80 80),(R u1 Z17 1)⟩,⟨Z926,(R Z5089 u84 84),(R (R Z7692 u28 28) u104 104),Z926⟩,⟨Z1925,Z5455,Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z5962,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R (R Z4408 u93 93) u117 117),(R Z6851 u104 104),Z267⟩,⟨Z1191,(R Z5169 u84 84),Z1191,Z1191⟩,⟨Z2186,(R Z5552 u93 93),Z2186,Z2186⟩,⟨Z3328,Z6122,Z3328,Z3328⟩⟩,⟨⟨Z440,Z4704,Z7056,Z440⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5270,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2388 126),Z5644,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,Z6280,Z3572,Z3572⟩⟩,⟨⟨Z654,Z4983,(R Z7348 u104 104),Z654⟩,⟨Z1752,(R Z5373 u90 90),Z1752,Z1752⟩,⟨(R u52 Z2669 52),Z5766,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3861,Z6480,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4279 u90 90),Z6766,(R u65 Z33 65)⟩,⟨(R u52 Z974 52),(R (R Z5110 u84 84) u93 93),(R (R Z7748 u28 28) u99 99),(R u52 Z974 52)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z5483,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u57 Z3020 57),Z5994,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4504,Z6888,(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5190 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R Z2239 u99 99),(R Z5569 u93 93),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3384,Z6154,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u12 12),(R Z4909 u84 84),(R Z7145 u99 99),(R Z518 u12 12)⟩,⟨Z1577,Z5302,Z1577,Z1577⟩,⟨(R u47 Z2427 47),Z5673,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3651,(R Z6326 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),Z5031,(R (R (R Z7446 u28 28) u80 80) u99 99),(R u7 Z710 7)⟩,⟨Z1787,(R Z5392 u90 90),Z1787,Z1787⟩,⟨(R u52 Z2685 52),Z5796,(R u52 Z2685 52),(R u52 Z2685 52)⟩,⟨(R Z4060 u90 90),(R Z6538 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,Z6795,(R u65 Z67 65)⟩,⟨Z1049,(R Z5129 u84 84),Z1049,Z1049⟩,⟨Z2051,(R Z5513 u93 93),Z2051,Z2051⟩,⟨(R u121 Z3058 121),Z6040,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4596,(R Z6922 u28 28),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),Z5214,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2270,Z5587,Z2270,Z2270⟩,⟨Z3443,Z6198,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z582 76),Z4936,Z7218,(R u76 Z582 76)⟩,⟨(R u30 Z1620 30),(R (R Z5332 u90 90) u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2535 121),Z5696,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z6372,Z3712,Z3712⟩⟩,⟨⟨Z782,Z5054,(R Z7523 u28 28),Z782⟩,⟨(R u52 Z1830 52),(R Z5410 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2839,Z5818,Z2839,Z2839⟩,⟨(R (R Z4126 u84 84) u90 90),Z6588,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z164,(R Z4376 u93 93),(R Z6819 u28 28),Z164⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5148 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z5529 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u47 Z3231 47),(R Z6076 u99 99),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4646,(R Z6982 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1390,Z5239,Z1390,Z1390⟩,⟨(R u76 Z2288 76),Z5615,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3505,Z6240,Z3505,Z3505⟩⟩,⟨⟨Z618,Z4964,(R (R Z7273 u99 99) u104 104),Z618⟩,⟨(R Z1706 u99 99),(R (R Z5348 u90 90) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2618 52),Z5731,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3782,(R Z6422 u99 99),Z3782,Z3782⟩⟩,⟨⟨Z864,(R (R Z5073 u84 84) u90 90),(R Z7596 u28 28),Z864⟩,⟨Z1871,(R (R Z5427 u93 93) u117 117),Z1871,Z1871⟩,⟨Z2888,Z5850,Z2888,Z2888⟩,⟨(R Z4170 u84 84),Z6660,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4256 u90 90),(R Z6743 u104 104),(R u65 Z21 65)⟩,⟨Z940,(R Z5094 u84 84),(R Z7714 u99 99),Z940⟩,⟨(R (R Z1945 u46 46) u54 54),Z5461,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z5970 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,(R Z4416 u93 93),(R Z6858 u104 104),Z271⟩,⟨Z1199,(R Z5175 u84 84),Z1199,Z1199⟩,⟨(R u47 Z2194 47),(R Z5556 u93 93),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3351,(R Z6130 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z462 u12 12),(R Z4712 u117 117),Z7064,(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5279,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2394 126),(R Z5649 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3609,(R Z6298 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u30 Z664 30),Z4995,(R Z7383 u104 104),(R u30 Z664 30)⟩,⟨Z1757,(R Z5380 u90 90),Z1757,Z1757⟩,⟨(R u52 Z2673 52),Z5772,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3868,Z6500,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4286 u90 90),Z6771,(R u1 Z37 1)⟩,⟨Z982,(R (R Z5114 u84 84) u93 93),(R (R Z7777 u99 99) u104 104),Z982⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z6002 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4524,Z6892,(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R Z5195 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5574 u93 93),Z2243,Z2243⟩,⟨Z3390,(R Z6174 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z523 76),(R Z4916 u84 84),(R Z7163 u104 104),(R u76 Z523 76)⟩,⟨Z1586,(R Z5308 u117 117),Z1586,Z1586⟩,⟨(R u47 Z2463 47),Z5679,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3666,(R Z6334 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),Z5035,(R (R (R Z7469 u80 80) u99 99) u104 104),(R u7 Z719 7)⟩,⟨Z1818,(R Z5396 u90 90),Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z5800,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4072,(R Z6546 u28 28),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4340,(R Z6801 u104 104),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5133 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2055,(R (R Z5517 u93 93) u117 117),Z2055,Z2055⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6048,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4614,Z6928,(R u7 Z336 7)⟩,⟨Z1372,(R Z5223 u93 93),Z1372,Z1372⟩,⟨Z2276,Z5592,Z2276,Z2276⟩,⟨Z3449,(R Z6206 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z592 76),(R Z4942 u90 90),Z7232,(R u76 Z592 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z5700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3727,Z6380,Z3727,Z3727⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5059 u84 84) u93 93),(R Z7568 u28 28),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),(R (R Z5414 u90 90) u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2856,Z5823,Z2856,Z2856⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z6612 u104 104),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4387 u93 93),(R Z6829 u28 28),(R u76 Z185 76)⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5534 u93 93),Z2136,Z2136⟩,⟨(R Z3259 u128 128),Z6086,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R Z6997 u28 28),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),Z5245,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5619,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6248,Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z4969 u93 93),(R Z7293 u80 80),Z625⟩,⟨Z1726,(R Z5352 u90 90),Z1726,Z1726⟩,⟨Z2629,Z5744,Z2629,Z2629⟩,⟨Z3823,Z6434,Z3823,Z3823⟩⟩,⟨⟨Z882,(R (R Z5077 u84 84) u90 90),(R Z7612 u99 99),Z882⟩,⟨Z1888,Z5434,Z1888,Z1888⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z5856,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨(R Z4180 u84 84),(R Z6688 u104 104),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39406 ok39406)
