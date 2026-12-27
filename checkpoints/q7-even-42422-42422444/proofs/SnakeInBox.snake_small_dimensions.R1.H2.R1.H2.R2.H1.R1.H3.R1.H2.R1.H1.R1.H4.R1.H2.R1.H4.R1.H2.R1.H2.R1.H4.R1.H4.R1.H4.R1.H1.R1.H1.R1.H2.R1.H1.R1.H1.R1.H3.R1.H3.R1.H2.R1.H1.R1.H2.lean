import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 828755799991205910) (lf 155653)) (node (lf 15369281669) (lf 1080949679992553500) (lf 15369281669) (lf 15369281669)) (node (lf 14564270279) (lf 136352327729216) (lf 14564270279) (lf 14564270279)) (node (lf 16175128805) (lf 138001998348358) (lf 16175128805) (lf 16175128805))) (node (node (lf 614411) (lf 3187075) (lf 1071957877122252832) (lf 614411)) (node (lf 3154468903) (lf 8486322023603420708908) (lf 3154468903) (lf 3154468903)) (node (lf 16174932173) (lf 14227865684) (lf 16174932173) (lf 16174932173)) (node (lf 13503521126143398363182) (lf 7305631303900850290696) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 12214255623) (lf 972878686393663536) (lf 14161240211)) (node (lf 136902151184567) (lf 8855473077860397006892) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076770979996205891734) (lf 1130485978969063432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577650871) (lf 6272568601973985820684) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 1106010) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1026932871938015290) (lf 15235342531) (lf 15235342531)) (node (lf 52232909938767) (lf 1130500273828397082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490073) (lf 882790193923571732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3440987) (lf 7969876227838769135638) (lf 1597575)) (node (lf 162730942447652) (lf 7896107269240841109532) (lf 162730942447652) (lf 162730942447652)) (node (lf 58829979639883) (lf 1117002666804510792) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 1130525565817438282) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552966797) (lf 963856091493089308) (lf 7453277329477995986980) (lf 112711552966797)) (node (lf 62126769446929) (lf 7527136367765052981292) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1080981565830070358) (lf 14430150867) (lf 14430150867)) (node (lf 1974511) (lf 7969741112153366380552) (lf 1974511) (lf 1974511))) (node (node (lf 1543675913) (lf 12886007872) (lf 972886383511928902) (lf 1543675913)) (node (lf 1564735) (lf 8855301946572114755638) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 137998104690700) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 8781343810401557757964) (lf 1007707) (lf 1007707))) (node (node (lf 12819095707) (lf 1053968765970890854) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 125351037239354) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3424553) (lf 855775192826560532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 116561923440716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 747672307484491784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695889) (lf 900814492534374444) (lf 7453277330577507614758) (lf 1695889)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 120960776315090) (lf 1053967664244621408) (lf 120960776315090) (lf 120960776315090)) (node (lf 1007715) (lf 7231979435594699227144) (lf 1007715) (lf 1007715))) (node (node (lf 50029725442067) (lf 1053954472319729740) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356260913) (lf 963870381855916086) (lf 35738356260913) (lf 35738356260913)) (node (lf 136354006221000) (lf 1130534357749841932) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754267504860) (lf 7010528436916257636364) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 87046201075363972919820304) (lf 774704901707366428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 9150485886046581620800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426180) (lf 1130534359360454692) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424567) (lf 972881979022753812) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3408241) (lf 7969741125347505913888) (lf 1630343)) (node (lf 97318390292621) (lf 125354795368476) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 15906726093) (lf 7231799291609604079624) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879456909) (lf 900819990360948790) (lf 7969885243834116915238) (lf 11879456909)) (node (lf 101717107957927) (lf 963864884700430380) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 131956697071716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1126035161941164210) (lf 720652908340871180) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 15944730714125) (lf 117657073090646) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 136351656640566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6510321749) (lf 1130491477466808342) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 8781650055176219508748) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 7896026204447548293148) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 116561118134336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007367) (lf 1130514568553513002) (lf 15504007367) (lf 15504007367)) (node (lf 3522881) (lf 6493974572352735019030) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 7231916392896497319958) (lf 548875)) (node (lf 6912663591) (lf 7527136358968959959068) (lf 6912663591) (lf 6912663591)) (node (lf 1646789) (lf 7896161336625625464904) (lf 1646789) (lf 1646789)) (node (lf 16175128777) (lf 1130511271360757822) (lf 16175128777) (lf 16175128777))) (node (node (lf 1663115) (lf 3416479) (lf 7969876233336327274528) (lf 1663115)) (node (lf 7449468967) (lf 864785690750566444) (lf 7449468967) (lf 7449468967)) (node (lf 16174915729) (lf 8634112170965712289876) (lf 16174915729) (lf 16174915729)) (node (lf 132507192058063) (lf 8781370829800298774536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691175955) (lf 9328869434) (lf 7305793455477668479024) (lf 3691175955)) (node (lf 34638576115739) (lf 9150666019036560490540) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348821) (lf 1130494775062216712) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161204) (lf 5903651734897633214476) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375612447) (lf 126452897726560) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 116554675683386) (lf 1613893) (lf 1613893)) (node (lf 122609909481630) (lf 1130512368456482842) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277083) (lf 747685501624123412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3342687) (lf 7010483408616565243930) (lf 1335443)) (node (lf 1400875) (lf 7822338307344378200092) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 126457259802696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 630578715964833800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 972878685588357156) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 8412580083304722071596) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 125358687682646) (lf 14430134419) (lf 14430134419)) (node (lf 1974509) (lf 7969759126551875895304) (lf 1974509) (lf 1974509))) (node (node (lf 5972877321) (lf 109960491647048) (lf 999917876880851032) (lf 5972877321)) (node (lf 34638576148527) (lf 9150485880549023481910) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769417) (lf 1130493675819008012) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007709) (lf 7231844329804901122060) (lf 1007709) (lf 1007709))) (node (node (lf 14966841503) (lf 1117021359777448042) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 15301640250) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 1130514567882424352) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 972868784883023892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 33538124898317) (lf 117658213859356) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738507) (lf 13690945612) (lf 14832738507) (lf 14832738507)) (node (lf 7584194667) (lf 882780298318872584) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695879) (lf 94567328907308) (lf 891813892429758502) (lf 1695879)) (node (lf 1458340) (lf 8412634126500250615852) (lf 1458340) (lf 1458340)) (node (lf 1761367) (lf 1080990361923141728) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 8191210127429340741640) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 13691347020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702560) (lf 117659958689846) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 52232909905947) (lf 137999446966292) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303889133760) (lf 8191120057635816423436) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 88521290514576) (lf 7822194192156302082076) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 918839883542921280) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 1130507971215212582) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391803) (lf 972886377069330452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 139273) (lf 3539313) (lf 7969759139746015428640) (lf 139273)) (node (lf 97318390243469) (lf 128653330300956) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 136353133035596) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 8191029983444245594120) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187977) (lf 954863185889493046) (lf 7969786166841337839658) (lf 1187977)) (node (lf 101717107859607) (lf 11543461932) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 131956831289446) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 792710503452540940) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 1080981567373705302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027619828400288) (lf 105559156588602) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 792716001010696212) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 8633895967397272535068) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 12885639232) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 101166881873968) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7305631311597431685142) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 855785094336987158) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 8412580074508629049372) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490495625) (lf 9150539933640156676168) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 1130525565012131902) (lf 16711983305) (lf 16711983305))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 828753601907441700) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 94564442914860) (lf 7583703087) (lf 7583703087)) (node (lf 1080977173958426768) (lf 128657088397396) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 131957436235982) (lf 7453223270889304653832) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 118209782145171) (lf 136348770959418) (lf 8191327243009885143088) (lf 118209782145171)) (node (lf 94905178124558541550600218) (lf 954863182198292534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 1130507969201946632) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130745) (lf 6493947545257412608012) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112407) (lf 786443) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 14227767354) (lf 55530505183301) (lf 55530505183301)) (node (lf 122609909481630) (lf 1130534358689366042) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440925) (lf 855771894291628052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3473761) (lf 7969714100451206758426) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 8633995046589074866204) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245347) (lf 6051162634893771505672) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647185) (lf 10470088732) (lf 8781505953182282924068) (lf 647185)) (node (lf 131953275011216) (lf 9150449846254446313516) (lf 131953275011216) (lf 131953275011216)) (node (lf 48933972254741) (lf 136353804124246) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952497) (lf 7969786148149640167432) (lf 17248952497) (lf 17248952497))) (node (node (lf 5972959241) (lf 1117002667811340360) (lf 7453367415764194721854) (lf 5972959241)) (node (lf 11732412989545260630046) (lf 918834385984782390) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 119311441764553) (lf 1130500272888872972) (lf 119311441764553) (lf 119311441764553)) (node (lf 761917) (lf 6493992581253686394892) (lf 761917) (lf 761917))) (node (node (lf 6509830175) (lf 16107233392) (lf 6509830175) (lf 6509830175)) (node (lf 125908377215173) (lf 16107044922) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 882802288551657492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3457387) (lf 999900282681540634) (lf 1105927)) (node (lf 33538393350157) (lf 1026906483659112476) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480325) (lf 1117004865827766348) (lf 15906480325) (lf 15906480325)) (node (lf 7584194661) (lf 999873890375335944) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1071957877524906022) (lf 1140957193)) (node (lf 34638307680279) (lf 9150503889449974857772) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470535) (lf 1117024657037197408) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 7969885227341442498568) (lf 2023635) (lf 2023635))) (node (node (lf 711654513434574986) (lf 1026937272601968724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389089) (lf 1080963973644025910) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584825608357357961242) (lf 138000520839188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 9150503900445091135552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676901) (lf 1130522264866586662) (lf 15906676901) (lf 15906676901)) (node (lf 3244351) (lf 6051225692985136201750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 7453277327278972731424) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 7084369473998944649260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1958095) (lf 9150548947436481200212) (lf 1958095) (lf 1958095)) (node (lf 1957999) (lf 828747002958528520) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 100064618610742) (lf 7969876238833885413418) (lf 1204243)) (node (lf 105015642742935) (lf 1080958476085887020) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 136355548954736) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 891789696731086860) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682651) (lf 14362435670) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1053947873035026490) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 1130512368188047382) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 909809593067159572) (lf 3244303) (lf 3244303))) (node (node (lf 6778298403) (lf 900805692213379100) (lf 6778298403) (lf 6778298403)) (node (lf 48933166948361) (lf 1116998268757999680) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143526599) (lf 1130511270421233712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 828752501456273430) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 999900282413105174) (lf 1335429)) (node (lf 3288653861) (lf 9150449837458353291292) (lf 3288653861) (lf 3288653861)) (node (lf 14564270217) (lf 117661166649416) (lf 14564270217) (lf 14564270217)) (node (lf 136354878750920) (lf 1130514570432561222) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112710479126669) (lf 819740903416971292) (lf 7453250307880231714852) (lf 112710479126669)) (node (lf 62126769446957) (lf 1080958476085575724) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 117654187360342) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 7010510420318724866056) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 963870385950048390) (lf 900825487650652224) (lf 972881985465417790) (lf 963870385950048390)) (node (lf 4094124061) (lf 1116992771199549494) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 972852294557827080) (lf 5973401673) (lf 5973401673)) (node (lf 16711884985) (lf 7305604284502109274124) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 14362001466) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517664) (lf 792721503199559712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227943) (lf 972865486348091412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 1053936882281627786) (lf 7896161312436369653788) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053954476615417994) (lf 8486457149184428113996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411765419) (lf 7969624018563054534664) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 828755801064947750) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 900814489917128748) (lf 1499315) (lf 1499315)) (node (lf 119311307530437) (lf 15435874394) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007735) (lf 909828288926007304) (lf 1007735) (lf 1007735))) (node (node (lf 1261056276323008520) (lf 112156226453515) (lf 8781623061066245931070) (lf 1261056276323008520)) (node (lf 12886466718) (lf 8486457137089800208438) (lf 12886466718) (lf 12886466718)) (node (lf 1117012018962530504) (lf 909804098395127820) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413))) (node (node (lf 53330676293661) (lf 16644104312) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 7896107289032050409536) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 1130507971080994852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178801) (lf 104465953177620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3285391) (lf 828752502127362080) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1116978477548699676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 9150611993433217990732) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 6124994647185017716744) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 11543863340) (lf 8191210143922015158310) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8855392013067104190508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65427317907479) (lf 8855491123045232099428) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056371) (lf 8191327221019652587528) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 14227767307) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 125356540198966) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321755) (lf 138002265882644) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 8191246158425383026700) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 9150359765465805717532) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 8486457142587358347328) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 138001058709546) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 7231817313704694988822) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3449251) (lf 891813892027105312) (lf 1138699)) (node (lf 3288719403) (lf 7896026213243641315372) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1035944469373648980) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897103) (lf 6493974564656153624584) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 855785096081817648) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8855464070661142249516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 138000521404464) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1071933684510261260) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017759898) (lf 128652189450330) (lf 120957017759898) (lf 120957017759898)) (node (lf 14161584323) (lf 954873077803057210) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034767) (lf 1130491477735243802) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 747682203089190932) (lf 3227927) (lf 3227927))) (node (node (lf 15369281699) (lf 85768349892636) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 126456722931776) (lf 13490512069) (lf 13490512069)) (node (lf 135805726941351) (lf 1130525564072607792) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 7231871356900223533078) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 7453250300183650320406) (lf 548871)) (node (lf 1026915284114751620) (lf 1116978477548388380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 7822338331533634011208) (lf 119310502125705) (lf 119310502125705)) (node (lf 16711999717) (lf 138002266783818) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155211) (lf 3219847) (lf 7453340377673756033056) (lf 1155211)) (node (lf 4228243499) (lf 8633895976193365557292) (lf 4228243499) (lf 4228243499)) (node (lf 16174932169) (lf 8486529211176512684116) (lf 16174932169) (lf 16174932169)) (node (lf 13503516619794991923246) (lf 7453205256490795139080) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 945853788618670227) (lf 12214919222) (lf 999900284157935664) (lf 945853788618670227)) (node (lf 16711688377) (lf 126455380754476) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 1130488177992351752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028512710705334) (lf 7231799293808627335180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 2214846491) (lf 737291) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 1053954470104891450) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 138001058578458) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 891797393312530452) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204363) (lf 3473755) (lf 6125039693076896153626) (lf 1204363)) (node (lf 162730271342600) (lf 900805693824106524) (lf 162730271342600) (lf 162730271342600)) (node (lf 58829979607107) (lf 13422559304) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084331) (lf 1130534361910591562) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 6346382602072256233604) (lf 85770967400476) (lf 7969786163542802956324) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 7822284272944942678060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916739) (lf 1117010363385905238) (lf 14295916739) (lf 14295916739)) (node (lf 16175194289) (lf 8191102041038283653128) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972877333) (lf 12885426187) (lf 999907981276201030) (lf 5972877333)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 6272613637970259607564) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 128649974775866) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 1130511269347491872) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 882796790993436692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 6494019610548032061466) (lf 9463472261)) (node (lf 26941055131685) (lf 963856088607408156) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 963882476886474828) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224435015574619766954) (lf 792708304429285384) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1302667) (lf 900814492802809900) (lf 7969786164642314584102) (lf 1302667)) (node (lf 12416606373) (lf 7822338316140471222316) (lf 12416606373) (lf 12416606373)) (node (lf 118761551708356) (lf 1117018059967332448) (lf 118761551708356) (lf 118761551708356)) (node (lf 1007699) (lf 7305766411889671651336) (lf 1007699) (lf 1007699))) (node (node (lf 50031738724379) (lf 1117004867103031372) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356260897) (lf 963870382258569270) (lf 35738356260897) (lf 35738356260897)) (node (lf 136354006204616) (lf 137998775795732) (lf 136354006204616) (lf 136354006204616)) (node (lf 17249018097) (lf 7305676342096147333132) (lf 17249018097) (lf 17249018097))) (node (node (lf 106113677910173) (lf 7084324429206577840156) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426148) (lf 1130496976098770982) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473719) (lf 999903577189629972) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3441009) (lf 8191102054232423186464) (lf 1122313)) (node (lf 130304007577771) (lf 8634112140179386712092) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 128656551526476) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187981) (lf 918834384642424843) (lf 7969903258232626429990) (lf 1187981)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 136354743648356) (lf 119311441748119) (lf 119311441748119)) (node (lf 991349) (lf 738667307118788620) (lf 991349) (lf 991349))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231119024) (lf 900825483422728250) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321741) (lf 1130493676490096662) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 693636807732150292) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 819740900128636956) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 963875879816708160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007335) (lf 1130522265135022122) (lf 15504007335) (lf 15504007335)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 7453277321781414592534) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 954873078608461896) (lf 13490495625) (lf 13490495625)) (node (lf 16711999689) (lf 1130512370872401982) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 3441021) (lf 7969885240535582031904) (lf 1155085)) (node (lf 7449600047) (lf 918828887084318764) (lf 7449600047) (lf 7449600047)) (node (lf 16174882961) (lf 8855473099850629562452) (lf 16174882961) (lf 16174882961)) (node (lf 131957436268774) (lf 6272631650169745866760) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3691241495) (lf 125353654517818) (lf 7969876242132420296752) (lf 3691241495)) (node (lf 34638576050203) (lf 131952938975276) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 1130496974085505032) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 6051225687487578062860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595991) (lf 128652189450336) (lf 2080595991) (lf 2080595991)) (node (lf 42336097181763) (lf 1035944469373550650) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967029918) (lf 1130514567479771162) (lf 14967029918) (lf 14967029918)) (node (lf 3293467) (lf 765699900402040852) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7231844337501482516506) (lf 1597587)) (node (lf 58827831877675) (lf 918820092333621276) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 8855491107652069310536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 5534653800828964536328) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046286980775231620) (lf 1080949681804935196) (lf 7453340379872779288612) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 8486367059599694495788) (lf 132504104607889) (lf 132504104607889)) (node (lf 963886882651390098) (lf 126458199326806) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16175177905) (lf 828759097586614280) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214764553) (lf 109960223260744) (lf 1071975470918910040) (lf 2214764553)) (node (lf 96111964126363120197550110) (lf 109963377180726) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288969) (lf 1130494775330652172) (lf 6510288969) (lf 6510288969)) (node (lf 1007677) (lf 7305631306099873546252) (lf 1007677) (lf 1007677))) (node (node (lf 8191210140627843104918) (lf 15704580202) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 1053968763756265530) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 972865488697360416) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 1071947978161569812) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539303) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 59926403964941) (lf 1035913683048022044) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 1026932871938179148) (lf 13758980237) (lf 13758980237)) (node (lf 7315742821) (lf 891787497707831304) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 1053936880133685292) (lf 909828290939273254) (lf 1695903)) (node (lf 1507492) (lf 8486421102795223040044) (lf 1507492) (lf 1507492)) (node (lf 52232775721031) (lf 15435874400) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 8781505937789120135176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897477251082) (lf 963886877818667092) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 12214550582) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909840411) (lf 137999715434516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7010555458514021908492) (lf 3195139) (lf 3195139))) (node (node (lf 105563922088092) (lf 7895981168451274506268) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687899719) (lf 8412634137495366893632) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789637) (lf 1130511269750145062) (lf 15369789637) (lf 15369789637)) (node (lf 3473723) (lf 972888576092618772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899086345) (lf 3359091) (lf 8191120068630932701216) (lf 4899086345)) (node (lf 130304007577765) (lf 131951865233436) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695947) (lf 963886874932985940) (lf 1695947) (lf 1695947)) (node (lf 15906676941) (lf 8781325793804024987656) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 909828291207708714) (lf 11879587985)) (node (lf 135802102669479) (lf 1026915279752134700) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 136354877866086) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 101164465160204) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 1117010364392734806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 105559559241786) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 138001058545686) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 101165136265236) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 8855256896282189807644) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1026926274868412480) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 101166881923120) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7453205264187376533526) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 891813891356016662) (lf 1106053)) (node (lf 1035927981061849222) (lf 8486367050803601473564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777865) (lf 116561655005256) (lf 1777865) (lf 1777865)) (node (lf 16712081609) (lf 1130534361105285182) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 7453232293481722200100) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 1026915279751823404) (lf 4362477613) (lf 4362477613)) (node (lf 131955221430416) (lf 9150666041026793046100) (lf 131955221430416) (lf 131955221430416)) (node (lf 131407344877774) (lf 7969732104954111623176) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 118209782210711) (lf 1105978) (lf 8781623053369664536624) (lf 118209782210711)) (node (lf 94905178115550791936065562) (lf 100061598400566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 1130511267736879112) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018073) (lf 828747003226963980) (lf 17249018073) (lf 17249018073))) (node (node (lf 6375596055) (lf 1138784) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181701) (lf 117653784674362) (lf 42336097181701) (lf 42336097181701)) (node (lf 53332690051105) (lf 1130493677161185312) (lf 53332690051105) (lf 53332690051105)) (node (lf 3490077) (lf 882793492458504212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8191075029336124031002) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8855355975473992138780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 7896161338824648720460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307900137643) (lf 6272523563778688778248) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253963) (lf 10469212171) (lf 7969903257133114802212) (lf 253963)) (node (lf 131954281685136) (lf 105564659515436) (lf 131954281685136) (lf 131954281685136)) (node (lf 102762974726248130400632900) (lf 786522) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974449) (lf 855785093397463048) (lf 1974449) (lf 1974449))) (node (node (lf 1261056276323024916) (lf 13422878792) (lf 7969876249829001691198) (lf 1261056276323024916)) (node (lf 106115691372703) (lf 112162400469046) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762043093) (lf 1130507969470382092) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020074998952721350716) (lf 7010501415318493364236) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4362346525) (lf 16107044875) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853765) (lf 16643981370) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 1130496975964553252) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 891809487940616212) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3506539) (lf 7453340374375221149722) (lf 73735)) (node (lf 90671650296583557193433100) (lf 1035913683048071196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 13690994764) (lf 13758931085) (lf 13758931085)) (node (lf 7584194637) (lf 1071931485487005704) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 11543085063) (lf 7305766428382346068006) (lf 2214731789)) (node (lf 34638307581975) (lf 112161729380396) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 16107044960) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 86871888846986) (lf 1053958870366240852) (lf 86871888846986) (lf 86871888846986)) (node (lf 141300197744825) (lf 1116992771199860790) (lf 141300197744825) (lf 141300197744825)) (node (lf 104576584825608357357895706) (lf 16845832212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 999900281742016524) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 8486276978811053899804) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 112163071557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 1130525563401519142) (lf 15369543845) (lf 15369543845)) (node (lf 3277119) (lf 6125012669280108625942) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3375481) (lf 7969786161343779700768) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 7379517379178834346028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 117661971955796) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 7453178234893030866952) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 100064887046198) (lf 7969885246033140170794) (lf 1812111379)) (node (lf 135802505322663) (lf 1116987273641721900) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 137999045009434) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 909804095509004300) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 9328918618) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 1080969471201902650) (lf 6644359235) (lf 6644359235)) (node (lf 121510263619740) (lf 1130514567211335702) (lf 121510263619740) (lf 121510263619740)) (node (lf 3260687) (lf 972859988789870612) (lf 3260687) (lf 3260687))) (node (node (lf 6778363941) (lf 918820090991296540) (lf 6778363941) (lf 6778363941)) (node (lf 1477229061188665412) (lf 12885688384) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131407143526567) (lf 1130512369932877872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424585) (lf 7453223278585886048278) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 7453340372176197894166) (lf 1597573)) (node (lf 2617548809) (lf 105563585773596) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 1053952271081750600) (lf 1663051) (lf 1663051)) (node (lf 136355549855944) (lf 1130525565549002822) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 95118293049477) (lf 85771235573788) (lf 7969759141945038684196) (lf 95118293049477)) (node (lf 4362477585) (lf 1116987273641410604) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 1053959967663145046) (lf 5839167571) (lf 5839167571)) (node (lf 202317723697200) (lf 7231871349203642138632) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 963870386419851398) (lf 900825487919087680) (lf 999903583229689918) (lf 963870386419851398)) (node (lf 4362575917) (lf 12214288438) (lf 4362575917) (lf 4362575917)) (node (lf 8120901719) (lf 1130522262853320712) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 7453178237092054122508) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150469) (lf 126450683035706) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401457315872) (lf 792721503602212896) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 999887084514967572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 128654404575370) (lf 954848889352650780) (lf 128654404575370) (lf 128654404575370)) (node (lf 1053955576127045770) (lf 8634031101774372962380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 129207851638955) (lf 675614712372822024) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 94561892663303) (lf 7453250308979743342630) (lf 1187979)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 15704342618) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 972878683709308936) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 112159514902604) (lf 8191327257303536304202) (lf 1269787)) (node (lf 105565935550622) (lf 8855392018564662329398) (lf 105565935550622) (lf 105565935550622)) (node (lf 119311374647496) (lf 909804098797781004) (lf 119311374647496) (lf 119311374647496)) (node (lf 2105581) (lf 7453232280287582666764) (lf 2105581) (lf 2105581))) (node (node (lf 4362346513) (lf 16643981323) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 900825485033406528) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 111063023042580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3309935) (lf 6494001599448057430048) (lf 1122439)) (node (lf 90673421238057828838834188) (lf 10469769244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 125358016593996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 6493929528659879837704) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 100059450884103) (lf 8781505954281794551846) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 9150639028225121796196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 8781623031379431981064) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 117656804606038) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 126456051843126) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241869909) (lf 138003608223764) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 8634031095177303195712) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 1130507971483648042) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 7453178242589612261398) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 3473785) (lf 909828290536620064) (lf 106507)) (node (lf 3288719399) (lf 819749696221659180) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1053958868151566420) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833839) (lf 828750301493461000) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 1080963973643681803) (lf 882806693846089776) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 138002266234954) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 5682272791614206427148) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084556) (lf 131950724382810) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 109957605818426) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034719) (lf 1130493676758532122) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 765696601867108372) (lf 3277079) (lf 3277079))) (node (node (lf 11611185285) (lf 1026906483658801180) (lf 11611185285) (lf 11611185285)) (node (lf 14564270279) (lf 128655746220096) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1130534360165761072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7453232285785140805654) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 8191120063133374562326) (lf 155659)) (node (lf 1368103) (lf 10469457948) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 918844281589432392) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 138003608961118) (lf 15504023753) (lf 15504023753))) (node (node (lf 1269899) (lf 3375485) (lf 7969849211738563002400) (lf 1269899)) (node (lf 7449468971) (lf 8855256905078282829868) (lf 7449468971) (lf 7449468971)) (node (lf 16174915785) (lf 9150611997831264501844) (lf 16174915785) (lf 16174915785)) (node (lf 132507192090855) (lf 7969714090555602108424) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5704491029) (lf 12214255627) (lf 7453340386469849055280) (lf 5704491029)) (node (lf 136352328261814) (lf 8855491092258906521644) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 1130491476527284232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 1138778) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 13690830906) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 1130507970409906202) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 909811792090447892) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3277151) (lf 6272613645666841002010) (lf 1335435)) (node (lf 162730942447624) (lf 9150485866255372320796) (lf 162730942447624) (lf 162730942447624)) (node (lf 99739700883462732043010058) (lf 8634103157169387765832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1130525566756962392) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7526974222789667537028) (lf 85771235835932) (lf 855785095276511268) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 7896071249239915102252) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 14362083414) (lf 14295916691) (lf 14295916691)) (node (lf 17248952559) (lf 6494019600652427411464) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214780937) (lf 12886040640) (lf 972888582535184458) (lf 2214780937)) (node (lf 35738356244527) (lf 7896107283534492270646) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973385289) (lf 1130488178260787212) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 828750301761896460) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 15435874315) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 131948912312378) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181492323) (lf 1130512368859136032) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 891803990382395412) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 828755800259641370) (lf 11074084997)) (node (lf 26941055131661) (lf 8634040082585348653084) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601103884) (lf 117661435084876) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444022773874507946) (lf 101164196724744) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1695883) (lf 963864887586111532) (lf 855785095410728998) (lf 1695883)) (node (lf 12349489316) (lf 918828888023990316) (lf 12349489316) (lf 12349489316)) (node (lf 120960574963908) (lf 15301640288) (lf 120960574963908) (lf 120960574963908)) (node (lf 811091) (lf 7453340364479616499720) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 13691314252) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 8412679167994082541622) (lf 35738356162593) (lf 35738356162593)) (node (lf 52233044189211) (lf 137999044263956) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 7453250294686092181516) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677893777) (lf 7379472334386467536924) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604253569890156580) (lf 1130500274633703462) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522871) (lf 972885277557686292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73733) (lf 3457393) (lf 7010528447911373914144) (lf 73733)) (node (lf 95119232770189) (lf 126454307012636) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 9150666036628746534988) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 7453160220494521352200) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715081) (lf 918834388870463542) (lf 8191327237512327004198) (lf 10805715081)) (node (lf 105015777091735) (lf 1035922479141044268) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 8855491124144743727206) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 747674506507747340) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 1035945571368353878) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 918839882200645690) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 720658405899026452) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 819740900531290140) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 117660629778496) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577847527) (lf 1130525563669954602) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 7010483406417541988374) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7969786155846221561878) (lf 548883)) (node (lf 127005875298467) (lf 864776896402423836) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 8412670170690432434248) (lf 14564270277) (lf 14564270277)) (node (lf 16712081637) (lf 1130514569895690302) (lf 16712081637) (lf 16712081637))) (node (node (lf 24740152582149) (lf 3473789) (lf 8191327234213792120864) (lf 24740152582149)) (node (lf 1450033) (lf 954857684640153644) (lf 1450033) (lf 1450033)) (node (lf 131955221430472) (lf 126458065109076) (lf 131955221430472) (lf 131955221430472)) (node (lf 1080995317913796814) (lf 6493992579054663139336) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5838921751) (lf 128652189450298) (lf 7969885249331675054128) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 136350985551916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 1130500272620437512) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307144792) (lf 6125012663782550487052) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 4228112411) (lf 136348502524000) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1053958868151468090) (lf 55530505150531) (lf 55530505150531)) (node (lf 14966964382) (lf 1130522264061280282) (lf 14966964382) (lf 14966964382)) (node (lf 3375389) (lf 792721498568917012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3408225) (lf 7305631313796454940698) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 128656283091016) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609002) (lf 5682227753418909384712) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 139275) (lf 1116978478823964700) (lf 7969849213937586257956) (lf 139275)) (node (lf 105564995944592) (lf 8633941012189639344172) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 128657222615126) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 7010555456314998652936) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972959253) (lf 109960491696200) (lf 1071978769453793374) (lf 5972959253)) (node (lf 11732417495893935505438) (lf 7822338321638029361206) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120967257) (lf 765688910721662988) (lf 8120967257) (lf 8120967257)) (node (lf 893021) (lf 7453205258689818394636) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 15704342539) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 15435874362) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 1130525562998865952) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 909820588183601172) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 855785094605422618) (lf 13221798021)) (node (lf 33538393350181) (lf 1053928081825939484) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1053954470105055308) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 909801896485748744) (lf 7315742797) (lf 7315742797))) (node (node (lf 927828394321723526) (lf 1080958477897957420) (lf 972878685722574886) (lf 927828394321723526)) (node (lf 1499191) (lf 8633995055385167888428) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1080992560946430048) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 7969876220142187741192) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897410068490) (lf 116557561413716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 1026920777310273590) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 50033349713947) (lf 137999849668628) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 7453277316283856453644) (lf 3219847) (lf 3219847))) (node (node (lf 105563922088080) (lf 774704903854850076) (lf 105563922088080) (lf 105563922088080)) (node (lf 98530627489893313900199942) (lf 8633995066380284166208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789605) (lf 1130512369261789222) (lf 15369789605) (lf 15369789605)) (node (lf 3522875) (lf 999910174259494932) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598025) (lf 3391859) (lf 828759099197227040) (lf 598025)) (node (lf 130303739076749) (lf 136349911810076) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 8412679184486756958292) (lf 1695943) (lf 1695943)) (node (lf 15906676909) (lf 5903651732698609958920) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 100064618561590) (lf 999900283755282474) (lf 1319057)) (node (lf 135802102669463) (lf 1035922479141093420) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 131957099724906) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 855760899175251980) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 14362402902) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 1026926274868150330) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 1130507970141470742) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 855766396733407252) (lf 3162383) (lf 3162383))) (node (node (lf 8338730055520019054755) (lf 100066027552796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1035933474257371200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 138001058758704) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 7969714098252183502870) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 909828289865531414) (lf 1138821)) (node (lf 126456052375686) (lf 8633941003393546321948) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564270217) (lf 963880277863219272) (lf 14564270217) (lf 14564270217)) (node (lf 136355549855972) (lf 1130525565414785092) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81000834017446539126980612) (lf 774704907143184412) (lf 7969741127546529169444) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1035922479140782124) (lf 3288702993) (lf 3288702993)) (node (lf 131955221397648) (lf 131955623329876) (lf 131955221397648) (lf 131955221397648)) (node (lf 1974385) (lf 6272640657369000624136) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 475147) (lf 891817192172601406) (lf 819742003734659206)) (node (lf 4362575931) (lf 1035927976698921014) (lf 4362575931) (lf 4362575931)) (node (lf 6510288983) (lf 1130512367248523272) (lf 6510288983) (lf 6510288983)) (node (lf 17249018041) (lf 7010456379322219577356) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375858207) (lf 1053967666459263076) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 117654187327546) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1130494776672829472) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 891800691847462932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 6272631660065350516762) (lf 1409359877)) (node (lf 129204227498147) (lf 9150503880653881835548) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 954875277229064268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 6493884492663606050824) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 10470121500) (lf 8191327236412815376420) (lf 385035)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 15301640282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952497) (lf 882806691161735176) (lf 17248952497) (lf 17248952497))) (node (node (lf 1261056275651919880) (lf 13422362635) (lf 7969885257028256448574) (lf 1261056275651919880)) (node (lf 105565935550622) (lf 954863183003811894) (lf 105565935550622) (lf 105565935550622)) (node (lf 136903762043081) (lf 1130511268005314572) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105595) (lf 7453223273088327909388) (lf 2105595) (lf 2105595))) (node (node (lf 6509830173) (lf 16107266160) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 7527172407557188288576) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 1130500274499485732) (lf 15772442819) (lf 15772442819)) (node (lf 3457325) (lf 909823886718533652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3162479) (lf 6125057710773940551712) (lf 188423)) (node (lf 90673421238059478307651620) (lf 1053928081825988636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832738445) (lf 8634103159368411021388) (lf 14832738445) (lf 14832738445)) (node (lf 7584194605) (lf 5682272789415183171592) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 11543830572) (lf 7453340380972290916390) (lf 3288473613)) (node (lf 65425170161703) (lf 954857685445673004) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 16643981408) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056419) (lf 7969903241739952013320) (lf 2056419) (lf 2056419))) (node (node (lf 85772310036618) (lf 1117009264881107028) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691323553) (lf 12214599734) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584816600607743361050) (lf 138001460477972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3285391) (lf 7453340366678639755276) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 8633850931400998748188) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 7896161332227578953792) (lf 118210990497987) (lf 118210990497987)) (node (lf 1062975421309026468) (lf 1130534359494672422) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309887) (lf 6272586621870053474326) (lf 3309887) (lf 3309887)))) (node (node (node (lf 109960357789828) (lf 3408249) (lf 855785095008075808) (lf 109960357789828)) (node (lf 1062944631225090188) (lf 7527091331768779194412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 14227816532) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929871) (lf 6051252706886319079432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 7969903260431649685546) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 11543511084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 137999850315814) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 972854491231715340) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 125353654517850) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 999881586956746772) (lf 3293455) (lf 3293455))) (node (node (lf 11611185315) (lf 954848888547131420) (lf 11611185315) (lf 11611185315)) (node (lf 1477229061188665352) (lf 9150611986836148224064) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 828753600967917590) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 7969849206241004863510) (lf 1204359)) (node (lf 3288653833) (lf 7527172387765978988572) (lf 3288653833) (lf 3288653833)) (node (lf 50032947060803) (lf 13422510152) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355549839560) (lf 1130534361642156102) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 112710479093893) (lf 864776899690758172) (lf 828759099465662500) (lf 112710479093893)) (node (lf 7583834161) (lf 11543199788) (lf 7583834161) (lf 7583834161)) (node (lf 6107603027) (lf 14362034262) (lf 6107603027) (lf 6107603027)) (node (lf 16175194349) (lf 7305658325498614562824) (lf 16175194349) (lf 16175194349))) (node (node (lf 7896026205551422750854) (lf 963875882433953856) (lf 1071961177267748926) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 7379562420672666271798) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332425) (lf 1130525561388253192) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 7969687071156861091852) (lf 2056315) (lf 2056315))) (node (node (lf 14966595743) (lf 15301640203) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 128649974726714) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098144) (lf 1130500274231050272) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309863) (lf 909817289648668692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 828753601236353050) (lf 2483134469)) (node (lf 1053936882281627786) (lf 8855392004271011168284) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498250) (lf 693629111150739464) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187975) (lf 94561892663307) (lf 8781415882289246978086) (lf 1187975)) (node (lf 1466515) (lf 8633977040986658373676) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 16107044954) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 999900281473581064) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 112159514951756) (lf 8781650096957661364312) (lf 32437673631771)) (node (lf 12819284126) (lf 9150539923744552026166) (lf 12819284126) (lf 12819284126)) (node (lf 136354006221012) (lf 1130514566540247052) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105565) (lf 8191102043237306908684) (lf 2105565) (lf 2105565))) (node (node (lf 6509830161) (lf 16644137080) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182341) (lf 8486403099391829803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520133) (lf 1130514568150859812) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359031) (lf 118759604551700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3342703) (lf 828753601639006240) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 8634103132980131954716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 126457528238156) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 828744803935240200) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940489) (lf 100064886734902) (lf 7305793449980110340134) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 116559775957036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 128658162139236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 675616911396077580) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 117657073041494) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 128655075131446) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241869901) (lf 138004682096660) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 819740897981153308) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8855392024062220468288) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400238163494748198) (lf 1130511270018580522) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 8191048005539336503318) (lf 3440961) (lf 3440961)))) (node (node (node (lf 221195) (lf 3506553) (lf 972878685319921696) (lf 221195)) (node (lf 4228259887) (lf 819749696624312364) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1080980466318442580) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 7010483398720960593928) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161207443) (lf 1080963975456096310) (lf 891813893100847152) (lf 14161207443)) (node (lf 12953526455) (lf 125355869110316) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 1130480481410842632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 5903633720499123699724) (lf 16577781975) (lf 16577781975))) (node (node (lf 120956816408716) (lf 136348502523994) (lf 120956816408716) (lf 120956816408716)) (node (lf 13624729795) (lf 13422362682) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001999) (lf 1130494776270176282) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 101165404733460) (lf 3293463) (lf 3293463))) (node (node (lf 15369347237) (lf 1035913683047759900) (lf 15369347237) (lf 15369347237)) (node (lf 1646791) (lf 9150666030031676768320) (lf 1646791) (lf 1646791)) (node (lf 135805189808295) (lf 104465953628222) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 7969741119849947774998) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286731) (lf 3440973) (lf 828759098526138390) (lf 286731)) (node (lf 3691372583) (lf 7379562406379015110684) (lf 3691372583) (lf 3691372583)) (node (lf 14564270277) (lf 112163608428616) (lf 14564270277) (lf 14564270277)) (node (lf 16712081639) (lf 138004682702958) (lf 16712081639) (lf 16712081639))) (node (node (lf 1400971) (lf 3391869) (lf 8191210140623480274976) (lf 1400971)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 125358553464916) (lf 13758963857) (lf 13758963857)) (node (lf 132507192090831) (lf 8191075019440519381000) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 12214951990) (lf 8781505959779352690736) (lf 1237015)) (node (lf 34638710399003) (lf 128654404042796) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1130493675550572552) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 8191029985643268849676) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228128799) (lf 125353654517856) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 116554273030202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967029966) (lf 1130511268944838682) (lf 14967029966) (lf 14967029966)) (node (lf 3244315) (lf 972862187813158932) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3318163) (lf 828750302701420570) (lf 1597579)) (node (lf 162730942431240) (lf 109961632350236) (lf 162730942431240) (lf 162730942431240)) (node (lf 99740291179273090748661770) (lf 125357748158536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 1130534363252768862) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 909828290805055524) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 864785692898099244) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 16175194289) (lf 7453250292487068925960) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972959255) (lf 963880280480464968) (lf 999910180299456586) (lf 5972959255)) (node (lf 35738356244511) (lf 900819987475267638) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901717) (lf 1130491476795719692) (lf 8120901717) (lf 8120901717)) (node (lf 1007725) (lf 7010483400919983849484) (lf 1007725) (lf 1007725))) (node (node (lf 14966579351) (lf 1080992562758418538) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 786490) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 909815093511405600) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 909818389160312852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 7010528444612839030810) (lf 13221568645)) (node (lf 24741897609229) (lf 9150548916650155622428) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 112156629221452) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 855758700151996424) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 94567328858156) (lf 882806693175001126) (lf 1302663)) (node (lf 1507506) (lf 918828888426643500) (lf 1507506) (lf 1507506)) (node (lf 120960776315076) (lf 1053968763756265568) (lf 120960776315076) (lf 120960776315076)) (node (lf 811059) (lf 7969849198544423469064) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 13690830859) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 8486466144289054965814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 51133398212635) (lf 87969184874516) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952513) (lf 7969759128750899150860) (lf 17248952513) (lf 17248952513))) (node (node (lf 864779649745649808) (lf 7527046286976412385308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172896167501956) (lf 7896125303430559924288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 138001058676774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 909835981346619412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020805) (lf 3482023) (lf 7453250305681208459296) (lf 4899020805)) (node (lf 130303739125901) (lf 8855491083462813499420) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 131955086458956) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 7969669054559328321544) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 7453277332776530870314) (lf 11879456905)) (node (lf 135802505339063) (lf 1053936877918961708) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653084887) (lf 128658296356966) (lf 135804653084887) (lf 135804653084887)) (node (lf 958549) (lf 765688905285664780) (lf 958549) (lf 958549))) (node (node (lf 33537319477261) (lf 1053959969877868630) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231053472) (lf 954868679756480570) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 747680004065902612) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 8486322014807327686684) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 105559559454784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1130534359763107882) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 7231844335302459260950) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 8191147084731138834454) (lf 548899)) (node (lf 100066766635142) (lf 864776896805077020) (lf 100066766635142) (lf 100066766635142)) (node (lf 119310502109321) (lf 8634031099575349706824) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175112393) (lf 1130522266477199422) (lf 16175112393) (lf 16175112393))) (node (node (lf 42334217805837) (lf 3506557) (lf 6272640672762163413028) (lf 42334217805837)) (node (lf 4362477615) (lf 94564040261676) (lf 4362477615) (lf 4362477615)) (node (lf 113263389507728) (lf 8855491114249139077204) (lf 113263389507728) (lf 113263389507728)) (node (lf 131957436268750) (lf 828752500516749320) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 84023517546408279781031942) (lf 131950724382778) (lf 7969903263730184568880) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665754) (lf 864791188308705334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 138001058430984) (lf 5973401685) (lf 5973401685)) (node (lf 16712130777) (lf 6272586616372495335436) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596059) (lf 1106016) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1080980466318344250) (lf 46734412161093) (lf 46734412161093)) (node (lf 122609909481630) (lf 1130525562596212762) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391773) (lf 101165807435796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7453205266386399789082) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 131954818023496) (lf 129206509478091) (lf 129206509478091)) (node (lf 109412288167125515646877738) (lf 5903588682303826657288) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 385041) (lf 10469212167) (lf 8191210142822503530532) (lf 385041)) (node (lf 131954281685164) (lf 8855301941074556616748) (lf 131954281685164) (lf 131954281685164)) (node (lf 51132995625029) (lf 131955757547606) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105585) (lf 7453277314084833198088) (lf 2105585) (lf 2105585))) (node (node (lf 5972860937) (lf 1053952273296474184) (lf 7305793463174249873470) (lf 5972860937)) (node (lf 11732417495893667069982) (lf 918834385582129206) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120901705) (lf 1130496974353940492) (lf 8120901705) (lf 8120901705)) (node (lf 892989) (lf 7969714092754625363980) (lf 892989) (lf 892989))) (node (node (lf 4362346527) (lf 15704612970) (lf 4362346527) (lf 4362346527)) (node (lf 125907840344261) (lf 15704342586) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 1130534359092019232) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 101166881308692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 882795696314450053) (lf 3441003) (lf 909828290133966874) (lf 882795696314450053)) (node (lf 26941055082509) (lf 10469720092) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 1080976068271931468) (lf 14832738501) (lf 14832738501)) (node (lf 7315742765) (lf 972852292208459784) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187857) (lf 1116987274648551468) (lf 999900283486847014) (lf 1187857)) (node (lf 34638307680295) (lf 8855355984270085161004) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 15704342624) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 7453376393276635529224) (lf 2023651) (lf 2023651))) (node (node (lf 87421711769747) (lf 116557561462868) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 1035927976699232310) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584825608357357961290) (lf 138000118136852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 7969786150348663422988) (lf 3227907) (lf 3227907))) (node (node (lf 105563922071696) (lf 774704904257503260) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 1130514568285077542) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211583) (lf 5903651740395191353366) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79174032212100) (lf 3506547) (lf 7010555469509138186272) (lf 79174032212100)) (node (lf 792728653582860428) (lf 819749694074175532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1827023) (lf 8855401042256591503444) (lf 1827023) (lf 1827023)) (node (lf 15906480301) (lf 6272586614173472079880) (lf 15906480301) (lf 15906480301))) (node (node (lf 1450129) (lf 100064886997046) (lf 7453340383171314171946) (lf 1450129)) (node (lf 105015642841255) (lf 1053936877919010860) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415255) (lf 136355146301546) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 882782497342128140) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397517) (lf 14362001419) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1035933474257109050) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 1130511268676403222) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 891795194289242132) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 864776894657544220) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1080969471202164800) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1130507971886301232) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 8191075027137100775446) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 972878684648833046) (lf 1204357)) (node (lf 1035927981061849222) (lf 8855301932278463594524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646729) (lf 9150548940839411433544) (lf 1646729) (lf 1646729)) (node (lf 131956832239816) (lf 1130534361507938372) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 95118293082253) (lf 819740903148535836) (lf 6494019616045590200356) (lf 95118293082253)) (node (lf 7583703085) (lf 1053936877918699564) (lf 7583703085) (lf 7583703085)) (node (lf 131955087179920) (lf 136353669906516) (lf 131955087179920) (lf 131955087179920)) (node (lf 202317723713644) (lf 828753600028393480) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 963857191810515078) (lf 1138746) (lf 909831590682116158) (lf 963857191810515078)) (node (lf 4094124077) (lf 1053942375476838454) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882121) (lf 1130514566271811592) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956054201) (lf 7231817308207136849932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1117010363385823290) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1130496975696117792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178785) (lf 909815090625380372) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 6493992588950267789338) (lf 2483101701)) (node (lf 94569476931722) (lf 112160655638556) (lf 94569476931722) (lf 94569476931722)) (node (lf 1053955576194228362) (lf 954875277631717452) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411962027) (lf 7453115184498247565320) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647179) (lf 819749693805658123) (lf 6494019617145101828134) (lf 647179)) (node (lf 3959873587) (lf 7822320301741961707564) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 1053968763756265562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 891813890416492552) (lf 958563) (lf 958563))) (node (node (lf 1261056276323024904) (lf 13422911560) (lf 8191327250706466537534) (lf 1261056276323024904)) (node (lf 12886466742) (lf 8412670160794827784246) (lf 12886466742) (lf 12886466742)) (node (lf 136903762026697) (lf 1130512367516958732) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056429) (lf 7969732107153134878732) (lf 2056429) (lf 2056429))) (node (node (lf 53328528777233) (lf 16643981319) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377247941) (lf 7822320312737077985344) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 138001058660388) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 972874282441244692) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3260783) (lf 6493992592248802672672) (lf 319495)) (node (lf 90673421184014633310388236) (lf 1080949679992864796) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906480269) (lf 8855464088253328293964) (lf 15906480269) (lf 15906480269)) (node (lf 7315693645) (lf 5903633718300100444168) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731785) (lf 11543085067) (lf 7969849215037097885734) (lf 2214731785)) (node (lf 65425170161687) (lf 8634031084182186917932) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 126459138850916) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8191264170624869285896) (lf 2056403) (lf 2056403))) (node (node (lf 86871821664394) (lf 14228185172) (lf 86871821664394) (lf 86871821664394)) (node (lf 141300197744801) (lf 8634103147273783115830) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810525) (lf 138001997414420) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 7453376395475658784780) (lf 3293443) (lf 3293443))) (node (node (lf 2886000675) (lf 8855211860285916020764) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 954868680561950784) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130500274902138922) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 828747003898052630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960827576454) (lf 3424633) (lf 882806692772347936) (lf 109960827576454)) (node (lf 1062946280693858444) (lf 7822239236948668891180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 1026937269984690260) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929839) (lf 6125039683181291503624) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570256915) (lf 1035927979182309430) (lf 8191327239711350259754) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 8634103141776224976940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 138000118751274) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 999876089398591500) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971467575436) (lf 126453166162010) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624713411) (lf 12885426234) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 1130534358420930582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 720660604922314772) (lf 3326223) (lf 3326223))) (node (node (lf 125905692565667) (lf 85767947239452) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188648968) (lf 125357211287616) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 135805726941383) (lf 1130522265537675312) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 7010510428015306260502) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 7453367393773962166294) (lf 1335431)) (node (lf 3288637449) (lf 7822320292945868685340) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 1053952271081799752) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 1130522267282505802) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 918820095219302428) (lf 7010555471708161441828) (lf 112711552835717)) (node (lf 7583703057) (lf 7379562415175108132908) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 1026938369496318038) (lf 6107619411) (lf 6107619411)) (node (lf 17248952559) (lf 7453232278088559411208) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214780949) (lf 12885426183) (lf 909834889216999492) (lf 2214780949)) (node (lf 4094009373) (lf 7822284278442500816950) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 1130534357481406472) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 8191048000041778364428) (lf 1007723) (lf 1007723))) (node (node (lf 10671579287) (lf 15301959780) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 737338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 101166210138132) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7305658335394219212826) (lf 4630618117)) (node (lf 128654337392778) (lf 9150539909450900865052) (lf 128654337392778) (lf 128654337392778)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498218) (lf 720650709317615624) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1302673) (lf 94567328596012) (lf 828759099599880230) (lf 1302673)) (node (lf 12282388643) (lf 8855337969871575646252) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 16643981402) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974899) (lf 1071957875511640072) (lf 974899) (lf 974899))) (node (node (lf 32437539397651) (lf 1026932874555457612) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 1117012018962530504) (lf 1130525561656688652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725))) (node (node (lf 6510092321) (lf 6715389547731715719196) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172896167502018) (lf 8633977051981774651456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 1130525563267301412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408183) (lf 909831583300042772) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3375473) (lf 7453232291282698944544) (lf 1368199)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8855491109851092566092) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 7010438362724686807048) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715085) (lf 864791188308672523) (lf 7969876236634862157862) (lf 10805715085)) (node (lf 105015777091763) (lf 963864884297777196) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 9150666049822886068324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 693631310173995020) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 117656804655190) (lf 33537319477275) (lf 33537319477275)) (node (lf 141300197630113) (lf 131953610063926) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241869853) (lf 1130488178931875862) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 8781559983183671934988) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 7527091322972686172188) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9150539929242110165056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911075) (lf 1130512369530224682) (lf 16040911075) (lf 16040911075)) (node (lf 3473729) (lf 6125039690877872898070) (lf 3473729) (lf 3473729)))) (node (node (node (lf 352267) (lf 3539321) (lf 999900283084193824) (lf 352267)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 13893214409) (lf 1117009263874277460) (lf 13893214409) (lf 13893214409)) (node (lf 13503521126143666798638) (lf 7231844327605877866504) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013756563) (lf 1116992772206690358) (lf 909828291610361904) (lf 12013756563)) (node (lf 16711622839) (lf 8634112148975479734316) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 137997836255240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 6051207673089068548108) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017759884) (lf 136348770959450) (lf 120957017759884) (lf 120957017759884)) (node (lf 14161600707) (lf 954875276826345530) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001951) (lf 1130496975293464602) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 855768595756695572) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565637) (lf 1053928081825677340) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 131954281152576) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 138001461477438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 8191102048734865047574) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p38617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ac02a80f5039e036405c8e010ee21d443bc810f09ae11bc70241cf8e4a1b5c3668d151a1611ac23781cf1a2e141468e862909ae326a930c77505461eee3ac87baa4bf35ac0c58d82a4af18a46b9525180fa01fc6bf5227a44e017c36c9251041d495626b810ea483017c91bc2e3041d489e39b808323e609c456f8725003200a4016922d24ae02fc06581810352066c05380a3087610f40ac9227034a4902913c029245a074400c873723e609c402f807f050a495402a922724b636046fc8df501ea11a42a58629085248dc0a4525d90b21e2292dc21f048649640378d16a4b30a1403f872508c618a4573822f0f521d343b780b901b635e42a58daca44f36d46bd8d931b7e36f407a80db244d495e02f833d05c647fc0378db71bda087c68752558e6e47cc1389253067a0b8c1788d6aa4a700a4916802d0e4a032c0d481a5087635a46b18d5f1ae635d412186290a962b9a920d2411acd494617182c4a3ff1cd405f80df23fd49066cb8dd71afe37946f080db04fe01f407a922788d2152c00151f38e4a494a56fc7370e4a2b7c913808323e64904928827124a7078c11f5251a4824934703524f8bae0f4a926c34f24930b8c19b5241a3e6370491392411baa086c68f8043232147ce9138adf04d237ec024924123e6375410e9248a3e7017c0ed91f3041d492e0b79234a493464468f522795be491491d8daf244e06946bb811f1ab9489e56f9245244e0ce2923c8830f09491639b872504e6490e13b923d810e48f2920cadf0e6e1c9405d80bf06720a940718273247f09dc91ec1dd047d1fa644087e88eab220c3b7400382921e143c4874d0eaa1dbc3ff80b90006109291dc19b24730d5419c4adf95be381a91bc78910b21ffa900c735240148d60428152a4171b64366805d00be0be49055233817e0ab2918c19b06a20ce2917c21d1ba948b60d091f6a4271dec42c879a95bf484c17e8adf2446379c39c8339017e030c0d0819b055a37ec12182451b82350402481790145484e56f92231bce0cdc903920b06a20d3c6d78dfb048609146e08d4100923574037812b1a3d2b7e56f92131c0e489617e833ca4270ce456fd2250e4a1b5c36681a9034a06840cd8e271aee484c71191bb15bd48ae08d807107fe13ea56fce1d0a0a135c56f5229912621aa912c7250dae1b340d481a50342389c6bb8d910a96388c8dd92251c39489e1a78e06a44b141426b8ae2a4471c94910c0870475487e2258436a35302248d4479d8eb21e7290ec04300dd2136444884ca4370b9408a521985ca485e1a88336881f103c03a5215810a03e40ab52139b2236bc90887390a9605e44e6521182b63572907c72508ca1184906ce1d2376388a905c0c7067948269018dc0a40f02fc19e520580be480e0ed820e80eb016c03a486580be076c108475f8ebe2192900c0e723ff0da419c51fd8e6e1b5402280470ba947ee023917aa3f3039403751f7810a055a8fac6d70d9a0f841f1847909fd47ce1718e06a3e3032c19c51ef875a1f162b684be8ec71d8c3e251ed8a661c6a0f3c1e503ce1b82385c4b5102a1c2c3b0c76110f947ae2b281b50b311f663ec8348a3a71bac3834169828605a2378d1d30f8d136e37883cb09b547a615c82c6a3cf1bec17f871aa3cb1bec3a283010e35478e0ef802ea3c3128429984c0a3bf12848eec56f0981476e3ec91d991261ef28ebc1b906911d763ae87dca3ab043416d47918f22204643c88108f031d843c0481d912620728e9c89310e5474607582aca39f203440cc8931031473615580cca3971a743a051c98dea145408684dc85430a840dd834ca38f1c1c2cb849790ee21e4417448d891a030424b51c5802e00ac1e04239810e077411c44f189ea13c408151c380b64706073806ea37f016c20c8074a37b1cf40e581c903360d8a281c37d0a0546ee044847306fa10ea8dcc4f50b1146de06080cb039146d603083e10dfa0f7a3f7c7ef10b21dea8d9c3e1236317842f586e0a35f0314064802ea35b1b942e481e18e6620f443c888a83bf077c0f086e0a357018423983dea35311d421d51a78df2161a8d2c05b01da468e20a8070a34303940cc81c6a33f11f4066519d8d9e1b6c27f519b833a16228ccc0e5232f06640e4519581ca46428c9c0e500b6103c03841cfa2fe46120e5c1cf017e072a8c8c05b082e01ca8c7c66f0e8146362378494a3171c945d7518980b6039c039440b80b6102a8c3c0eb06b20aca281c08908e610ca27ec5030da213f28c2cd170a9634728c1c19d039145e6044837722f14606236858b80c20fe41ba83e08b0f162c0658586a2ff06748bec46f0b1945ee02d80e90817102c0385179888e11ac2195177894e12a436f9173058945d63998347110e22243ed5173840207e401751718dde14b4385516f8cde45b636b916b8ae21d028b4c55d0e42107c326854f0e6620748b3c893110945960f18236a2c71b8c38485c322c321d441dc8891075457e12a915d8e661ed4433888ca2b71c842ae841f0aa9456636f82c6a2af15642a851558dc61bb428d870aa2a71b8c294870ca2a31b8c377870aa29f0c7418f8aaea29b285c18d89d6a297128c252802ea293195414c869a861b1c8c15b8323062a0c328a3c1e3042d45162ac87210aee127c2a751438ca6158c22051418532195412a513f84120882383c6e30e0d) (ReplayFast.packedGroup 6 0x3244260932526364c8c08681991abd1ef63e3918b25e24bcc6c183591b0233cc15b93170e721b64392810514d20b24181817d19de012466786ef22e24ac44398d031126087409087bd05b94c9639c86d90e4a1b5c2628531185a0b24036804d232a340a991d31702364c6c0868d5ea64301bc02282c8a63f005c021931d82fe055298dc72519594c6642c8772a62f1c944d553158d4e1a3a989c3d70a091c2e371849d0a4e156c38547618ec22052988c4970b314c3e10f8d7aa61b0d3c19b47c78f8e462a982c6d905914b66134817e903f222440f47c78f8e1c945fd86d9246e0b2496c92eb25fe35549828121008a3442985c12b1a014b666c28d4506a235e408f812b1abe340c02292d8a60f0a741a347c78e3a0c5494b82b7061e1f1c449882b067e0cdc6ff92ff020e361436687250dae0c149838575021a32ec65684ff0a66141c6488ccf0ab64c260df859ca60f021470881a302ae005c6aa9305823e04846d091951a211f663e388930fb14c0e43c8876a6031dd405c52ff9b0a48546b652fda476491297dcd6b25f348546c152f79112203a97ac23f1bb54bc619f92f123154bce3928b7125e31c9494b832317f54bbe70684631c254bb6042872504754bae0d0833ca42b067c90a52e9824a04846a4924b1a414b9e10182c8a5cb1c9423892738d421a3a6a5cd7f0c52362a147c28d051e073c6a58dc7043208746db8d0f24b6480605f80e524010a3e6a5828f1b8e086410e8db71a1e494e02292e2a30b4614681428f851e0ce419e8d4b0e4a0bc492984710d25494e39a828d06d21b3436b85fb22fe14146b58e0524a62b8a147cd4b24460a3439a8725019606040d081a50352066c349925106d249cc2fd8337059a2acc7008e0508ca0a3c14d8d6b1b06135c07a925ea5ab11c4066525584f209ec6e14ded80aa37946ef8ded032649526a5cd4b25aa4ad4918873902f24b9402f82e3240e0cf410780c30032028c95e89daa5cb35949578d94a5ab068496a52dd843e36c295ed2bd25ba34840ad8d24a5bb05940ae8d44a57b35246bc81611a4d352e96e923125c6005c02292bd243608646a5811f1ac54b8e02d92bea5bb4b74971921b80ba069490d52e3a4620874970cd051a02047c67f52df8e4a1a2c349869508ba496296ec6d90dae4b540d281a102054b6e1a880e5038d4b6602d82e5240e01ba96ad2d506794a7694e8d5f030635823a6c28d0e994b5e11792c381721d543d447a791021e9a94cd2c3253234ba96ac2fd06711d36969874ca37f01148df52d380b603a420b8076a5a311ac21d52cf8352163295cc05b01d21d661ff80768e9b2b7c959821d0e9a118c23392b68e9b2b7c95992b9043a036c02b827f039e4b3c685807f01721dbc3ba874d0eb21ea43fd885b25a24b4c1228cfd01064b52969c05715be09fc03f80b90ede1d343d481d725a54b56962807f04fe012496a8297243e345c314867d0bae176468a806101c611b41fe80a707c210f41b58426a5ab075c03f92d38e4a1b54366822f0c52345c95b91bb0bb217fc58152d183ae01fc13f8241248a08bc314921f1a2d4b3e39280870476491413292c4a5831c946f091bb1bbd4ae695992c124624ae2966c725086e4a8c21e803301254b2e4388798a593359c6a781211a154b1e06c80d519f94b1610c821d1a0d4b0e12782451b654b0602d92c103360d4407281c700de49fc00b91f6a583016c95e92bf81d201ba95ec045257708646c952b9843a341295bc7251a2e46ec68a52b3a5664ad60d282e506794ace0e78d65255e48c46ca52b181ba01ba957c11f1a994ab6392846308ce373c8dd8dcca4bf015405c925f021d4aae44987c6a55303b40e652a781b2035490f8cfca54b032c19e52a38e4a02248dd8437089634da950c0db01b2341294fc19b06a2073294ec185031635e294dc4cd19354a661218d28a52f1c945ae52958db21b340cd923105f20cf2949cdcf0bb23862948c8830ecd4a3e3928d7d1b1617648dd8d88a2cf1b2c399916710d548a6365922910714a3602480a2a5170ffc940528991061ea28dcc47923714a1e0c1815d0172024c942c76d11021d92941c0830086028a940c05d00e249fe39c804302f9487e235921ea4fb118c2338e188eb71fc405c875b0eed1d463a8927b8ee202e293cc0b9079e1dc493bc8710fd949d602b80591b99487e0418725243d49ce39a86d90d9a0be41b48336a4e30dc426b83d2a4df47dc014823ea4db1c94231846724d737d48dd8df2a4d318a41b8854b0855499e8dd8e1aa4c311a48bf8de49bdb03c407a922d1afd073e56f81cf1bda48da92dc0452321496693080b8a4a7135c70052378db20b1a913c08923ff11ac0664deda48a488c02f87390e4a0b8c9189207067a083c06180cb030206a40d08019005a07440ed817b087637b48ff8d9d1b0234c46da8dd71bf237d40ae854b048e27328ffc05523fe489c92c8243048a34a2913c05524b636f28ffc73902f634bc6d98d7f1b2e37846f2824f02ba152c4e64ded834a030c91192531acd073e02f922703b648dc91391ff039e06940cd8deca4cb21c43bc4ded9bda0124931c05f00dd497e3bc88710ee137b66b58d0f024a367a0e7d1ff244e076c024808323e6017c56f873506720cf40668369059a0bc492592510422497c6c18ded04fe117402f85ef00de)) (q (ReplayFast.packedGroup 6 0x4e0606593678e4a4c52999c6d50d9a1c946bb85ff0c5246ec6b9532781861c940e881d7047e359a6dbc30b065909a636c86cd020e04949cd932726660c8417d826891bf1c94231846727051f469c080b88f331e6443887d1065d09a616982871a9206040658053043a086c6db8d792766360c6c08d7b06b24d2413488df26ce35fa6dbc21b043a0b4c6db8d9d26fa0c2c58d4db7843608741698b1b06164dac6db8359164536de6ec93491b6d4cce9cd81252666368410e8dff1bde0d649da53b98c52376a999c107024a4cca9dbc19d03523682993d327067e4e6c0928107043a4ed4999d2952666367a9dad3791bdd21b6444886d0d954c9e19f939b024a041c36c86cd06420bec99393b5017e08749948df8a76b067405f821d265236729d9cd8f033a35e2993d2f105a62d2c143833f27664c9c2bb8b54a64f24142ba81071a92060402987390d9a1cdc39286d7169213fc28291bb1b16118420f8b33276a02e492f8771001621c43cc820b264e175c8c0845aa76b1c948dd8d49019602fc06c80d11b0234949aa83fb1a9612543538d90a767041c2ba8b4b03021b3436b807d01ea2d542bb85791692497c27f850500d60fec595539b824a041c6a480cb01861b6436687250dae35f46ca9295033a0bec6e48dd327364ec42a58dcf237610ec6e68505005a135c11f8dc306162e629d8cb4b06462e7a9cdc1251b2a06746e98107252a372436c86cd05f635246be87250dae4e6c6e1830b16362e7c2a58dcf021a4ebe8dd850517314e6e0928d95033a374c6a48d7d0196030c392823f005a077421d8db11b9e152c5f48dc706b24e6a9d6c30b06554bd6061872503a2075c97a53ab82b635529d4c03302ba02429d3cde726923702993cd49043a086c9938d80a74b01fc03d80811a5e4ce690f8de09a934ce40cb92151a914e8e14182791bdd4e860928daca73f032c392845f08c6386c713939d8bf61a4a9cdc21f1b894e662349387241d4e5e1458de6a49f4d349c88db2842f032c06380c30e4a38348dd843b1c1600b41b584d7249e085a9cac1251b514e4e26b8b98a723031c9015209859a031c904538f8196031c06180530e4a46ec21d8d71005a0dac1bb82171ade175c9c6c3ed079d4e2e2eb8210a7130cfc159538781961c9499bc5e90d25352699b81251a914e16234920ea70736a48dd8da4a7031dcc9bfc8590fa54df66cb93491b254dee35982b0a6f302fc9945339a42a065c99c53778e4a11842328d73237635c29bac1251b414dce6f782d31ad109a606780d701a235e4692835904d14dc69788b708eab004405c87550e954dbe3ba822d26db209c3d6536b8e4a36d491e8dd6a6d30b9498653339b424ad4999536783ae0cbc39287d10faa21c441387990eea082c05c85d708d21a4c907535da6ba36429a4c1dd26914d9621d8dbca6c706640e653618d66461a9afc8830f9e0cc29aec30b1bcd4d6e0ac81c8a6a7063403e93528fcf21c43f353598d46461a9abc30b06611fc63eb87f0a6ab020c392826104754d4e19581470faa209c3c55285a50a02e29a8c76f01714d3e6eb830b1bdd4d3604391f2a6974c941a653498e4a021c12f823ca66f048499b524183b649029a3c30b028d354e0908d52a68b035c0688d9d1b264abc6935343861608b29a0c559093e15dc2a8533f8aee331299ac1a106714c5e11088778f4621ea0a9c0850e720ab405f80e102fe054a407c31b05260d323aed31719e64854042814f0e721b6439286d7175e4cd40d6819723ee492c0148017058e1ef416482ff17f633bc18a806d0dc630b43ae8b0704060a4c1a687db0fba222443c880f10ee4cfc2628c910a4e1c3299fc6e30e4a32ec1c483b1192212742ad852709651d763928baf062a06b436c86cd0e6e4bf417d820523e609cc1468221069a1d743d0533d8e6e1c9411f82748f9322243e4533b90b21eaa974c08502a61ce40bf808b242a4ba499ccd43266f04ac6b0533599e648549989215266735840908d48a66304ac6a2c1251a8533ce6798d44a65f08bc996c09126571eb4413876aa6531acc15953279af64c8e070826984d20ab2957c08301c209a49464cf39b064c5c6bd872519e6340c02d92af008a4ac48ca92bd14d133ce6799323029d4c9698187dca64704840958d5f1af206641748d7d043a360498dc0eb03994c5e36c930b83de0b22957c05b0e7205f493f92b099e71ef40a747c787da361a3dec6d905fa0b1a0a7c7390db21cd439287c706424bc497993170f7a06b41b3814f1a8a05e453492bd01c204ac9908d02829f1f1c3de8725029e2d723abc7ad0022209c3ab414fa42a33cc98580bf1a86021439a92f125e60c840d683670e72053c0aa817f260a48540249317255d053e05f92151a8602143928017029e4c1453481651a4609a4051530ba42a33cc6a180850e6a4bc49798321035a0d9c98b873902a647dc0bf801701c24abe037930aa52f1c246a6c73310ea22244434cf385a64abc98b86d919e51e8e43387a28f7b1f1c98b86d9252e1ef46bc92151ac20b4c6ca8cf3a4060b223dec7c7262e1ef46a29215032e47dc6a1802905a6083c6a647bd8e4a1f1c4d7931725e24bcc3de9215032e47dc0a98029002e07140378cf306b2343c09092fa99e733cc6808d69043a083c6b24cf382420b4c1078d088f7b1ce439286d70f7a) (q (ReplayFast.packedGroup 6 0x46ec21d8e1b06d60ddc69448df8e4a237c234938285af0c2c5cf8db31a92019c9a692510302014c366871d0e4a1b5c05c876f0ee21dcc441887110b21e143f687d306620b349e78d930332067416b80f5028e157c1688549093e4ebc7104d93a69a1cdc9c88d9304e24e3e1218a9c85af019c9c78d7285a30b5c1689166a79f032c06186d50e6e1c943728cfb17524e4421b843b24c30ea42ea44d9a4a20604366871d0e4a1b5c6cb8d7f19ee49840cc819d0172359c6f2876f0ee21dcc07a888310e221643c28779104a134c6f092c12376135c282810f06462e62269c0f50a961894310814d0292160c2c283090aca13642699166a78b49440c0872519e64bc416693c51b2e49840cc819d1ace379407a925f09ae32ec2a592c0a78b0c2c8c5538388ce06749335365a3763882703d34d24a21c94134d3b71b4236147098ddb1c2206646b680f52706085e0c0826901721dc443887ed0e4a383410b91bb059a382c26b925e9b674f3c14e8db300ce032c392868f039e1cd40d68367279e0a5c9a6938d1a921cdc9e293651b22379c6db827103b6019c063820f1c0e0ba49e9c1251aed4d9603380cb018e030c392821f27a6083c92792f3005a076c3149364a7a73524033934d24a2060402993d301721dcc42c87d3059a0cba9e9c7250cea2fea9e8c29317fd4f3e03380cb0e4a36cc34781cf0e6a06b41b38bff068a4f16033821f278a4cc60928d6c9b6706b46a48067269a49440c080c700a61cd439b86951b664f1c0e78367271a4cc4120827104e6076c90f82110bde49f492c8345279704949e6527da4fa387422f8e22a663019c9a6812502564f346a793cb04864cc29e6ce11034e35b29e5c34515654ea63b680b8a663019c99881a71b7e4ea47025399a43e38326dbc34506162a226d9c067273215d40d68d4900ce4d349288181018e014c9e381cf03564e3405c877310b21f4c10f93c5068a4f2c6bd8db71b654f2e36c81db041e0ba416353c5a78a36e29e3d38700cd4f166ff93a985d24e429c6d3a304fa376a9bbc0d90d4e3672033c0cb0e4a49cc03342698e4a11842328e0d2376382a033c269034a019c999d33305120a2c6e453339baa0a1c7094067a6ee09a40cc81a52666030c39280671baa36bc7098e27271a379c11f81dd043637029c6cd491b2201f40c08053241e02e43b788830f0a032c0618725061648440a3814b0002152c7118437087a4a1c16ad21f1a81019e9bb8269034a4ccc6a4872500ce374c7088d8f05aa3794185938d08c6119c933d2671c414e3616a8de503ae35246c7807d0302032c06180530e4a02e43b78771110621c43d487ed046618a471091bb0876386c1b583770bb234a69c68e1485ab030c392823f03ba086c6df4067a6ee09a40cc81a50302014c39a84691a520d9c03393a900fa02e43b888710fda0b549e38d951b92373c9e28dc4a7930d145f453c7843a086c9b553c5868a4f0e2a58be8a777152c6fa53a99a924df2033cd291a92019c9becd7d043a3602694c46926ee35240c080cb0186014c3928d290eba35f49be92511afe352c05c8629237610ec3b8928f1b120dac1bb88711b0e1fb49c6537d9a924b369a4821b1af534a6134819900ce34a46ca821b26f934a623493770302014c03e80b90ee221c43f6806705aa1dcc42c88250eda22043b28269033235240618725259a4eec694854b1bc208ec9aa8241275234f2694c2690332060406580bf0b0616546948ddf1bc64f061fd93bd8d661252694cd490e724d549a4817b149e057410d8d28a7771ce46e78dc30a964d540bd8d2b02ba293a966c46926ee0604029807d01721dc443887ed00ce0b543b98859104a1dbc44187fb04d2069436a86cd0e3a0f242ff92cd19ea37246e7854b06e210ac5cf85850b0632e42d2862106120c1c26a84d10b26459a966c4690302014c03e80b90eda22043b280c30e4a176469b823b26aa4d24120821b275234a269bcde10a9632e216ac0cb0186014c392841b087600b41b58377047e37746e193bb2581019e23493770302014c03e80b90ee621643e9877110e21fb43b688810eca09a40cc81a50196030c39282d5237610dc21d843d06d60ddc90f93bd277e019c69b815d25994efe03e8dcb1a5600e40ae809280cf01f402985d9079e019c1f692871a694ef60298d951b4a368c9ddc5d927190b560c087251a860b549c18e0c85ab1c74392830b065a2e7c1988baf0686152c2a485450c4e188c6e78cfb059f0b5416791669a871c946a18da0a76b18a45ce537784d206640d293331a921c9406b80d901a235e46d08dad1b5e36746939355243e365c6a1cda9061618a42a58b9c84d309a406187251aca350c6b3823f03ba086c6b14d4384d235946a193771aed4e6e06c86a71ad14dde10e93811ad1350e1348d65266635d49bb8d491abe1c946a18d732707152c993c6291975350e9938d491abe01f406580c300a61c948dd843b1ae20dac1bb85d91ade00e41f683cf0fd6220c3a5801101e6350a999c2691a921b6436681a9034e0bec6b68d5f1aca087410d8d691ac64d246b3830b2666082458d533384d2069c6b2821d1ad24e046a48d5f035235b410d8d632692359c185932700fa0a1c0ce8d6101ae0604029938326662eb29c1cd770daa1b34392823317561ea42ff888323761dbc6b984630171) (ReplayFast.packedGroup 6 0x4f1c0a1815900723524033934d24a2060405f80c300a61c9405c876f11061e143d487fb2742355c8dd8d451b5e4edc6d484d90c52109c118843d011e09040548d269a8b069c0ad8d449aaf36940ad8d56a743019c9a6930ea41b48349d793a11ae94ebe90687250a964e7c8dd93ab9b5204946b9539f80724cc66d281251ae149a60ae92a2a41b019c1348039241e4d3410b8d4924a2060402981a505ae0c2c14180b9241a1dbc44187850f52051c005822d04823524033934d24a2060402980b90ee621643e98269017e4ebc196520f81961c949b393851c364e7c9b2520d80ce4d3401c8217034a0b5c1418d4924a2060402980b90ee621643e98e17241a36b40ad8d5aa41b0b5c141830b0e4a152c6a7832d036636948dd8d429a9f1c9490642d78e4a382c70891bb0a96383210bd2c10a96379201ccd4900ce4d34928818100a6385c90780391b2235fc6a78285017106ae3148e0c8073085c0d58b9f24d200e416b81a926624eda16bc21724d2483c70b8d4900ce4d34928818100a60b5c9eb80b89adf03d46b342d79ade085e93480391c2e0f24033934d0d9a1c9436b81ad033606747038ddb1c264eac6b6850509ae3834314854b193506ae10b92690072483c70b8d4900ce4d34928818100a64f5416b80b927b60f2436686d70a0a06ac9e98ade85af49a401c82691a92019c9a6925103021dbc4418785029203d416b8d6ca7ab49a401c920f1c2e3524033934d24a2060402993d501724f5c9edc1a927b3376c1428e12a7af019c9a68d4903562b7c142930fa61e365a9eac0391ade15d40d493cb276d35be934826900ce35240d5924d1b3e0494934920f00ce032c06380c30e4a35d42a58d73087634a41bb8d6ea4d300e49078e171a92019c9a692510302014c08381a5279a376c709828501721dbc44187fb275649a470653ab9a92019c9a69251241e060402980391c2e384c6ed82850172032c06380c30e4a10ec69483771c11085e01c8e1707923524033934d24a2014c36687250dae050c09f93ab035a06640cd819d1c0e35b42828ddb1c26135c1428c9b0c52085a9e9c285279f359c6f293c589ae32729d5d3ab034a09a4033924d1ad7367c0928d6aa75700e49c4d3ab1b4138565cf830b1ace379426b85849a9f483c70b80671a92032c06380c30e4a4e5c21d8d2906ee361a07bc43d086d00e66a48067269a4944907818100a6385c69a80b90ee62164412876f11061fec3c2871d00724e5c9c48de719ee37841b88e151b2e353c9c08de50a9610ac2c18b9f0292161431286210b260c2418380f709aa459a6a7c067269a056c6a753899c2e00e49cb8d4900ce4d34928920f0302014c69a80b90ede220c3d4830b271208b412093c4a713385c01c939706163524033934d24a2483c0c080531a6a02e43b988590fa609a405f80c703a24d3469a820f059a1acc9c4832aa78b09a405f937aa75f0cfc156539d8dae15d436683c90a0a2e7c5cc854b09ae35ca9cbc067269a35249c5c75d270f352c6c853838c5210aa9c0c067269a069c987c1251acd493e2a58a4e9c2b06040cc819d1ace379426b854b0b0934d614193968073483c70b8d4900ce4d3492881810196031c06180530e4a106c21b843b088e487c21e80391bce37741458d29017100e6016920f1a92019c9a692510302031c0298283017200e46948d871a6a0c2c0198e15250e06646d14e158aea0f2436686d70a0a4e4c6b74d298ee221c43f6836b005a014c1f6938b079d00e66a48067269a4944907818100a60a0c05c877110e21fb40638039033a4e2c69440399a92019c9a69251241e0604029828301721db444087651c2a368c6938039257a024a70ac283241e3524033934d24a2014c98781a71b1e38549278d3ea61f0a0c9078d4900ce4d349288053024a35bc6918d5f249f00e4943520f9c2e119c2328e27033a069c904d3d31b5d385e9c082689c0f4edc708819b1b5936ce9268e0485af49346b5426980ce09a416b8def270e073a16bc06704d20b5c93693871bf50b5e033934d04d2375c6a48d810616032c39282d71be646ec6fa8d691bf6364e3148bae9ad31c949ce44d985060c2c006800f029a108c11942d79a92019c9a6925104d2375c141818100a602e43b988590fa635241348d8100ce4d346eb830b0302032c06380c305ae367426c8df9034e04946b444d9a69a375c141830b0e4a2e7c198854b059a37d421d8341805a083a16bc3c90d9a1b5c0cc819d1ad214149c98df884d3019c9c38db31a92019c9a6925100a61c940e7938d04d20b5c033934d039e4e346d983410f8e136246fc30b16ed1f1e23188de89b33524033934d24a2073c9c6818100a602e43b988590fa60b5c19782cd065a136410f924e89b33524033830b27224c3a1a0cd4900ce4d34928818100a636bc9ae819d1c4e483c05c877310b21f4c195821f24110b5e033934d039e4e346d98d4924a2060406580c300a61c9470382d71b2236bc9ae8199033a35dc71380f5241e02e43b78771110621c43c287ed029a152c71191bb087638741b5837709ae0f341f68e1685af014c6a480671b66073c9a6938d1c0e0d0492881810196030c39293c509b2188c314862711be02e43b888710fda0b5c6bc93b31b1606648dd843b1abe36241b5837709ae1f1c1e64d298196030c02987251c42)))) (q (q (ReplayFast.packedGroup 6 0x372e6e581ce9c1f1dcc42c87d30182388c142818f06160cb419f8e0f1bea0d140e68da89c1f03049944e059c461b543668e049b4b152c6d24e058bfe4a4c5d64dcb85e248ec9ca8d4e9b7f00e46e78dbf1c1a36dc19c4dbf9b9e075c1428cfb031e01f438e830b045a08cc19683310c9e0c6c31382ce9b4b1c940438da49b6f0874701834f1be936968f9823f1b9e077410d8dbc8297022423b8725087600840a5868e9b470d3c7024d9f9b9a08746f94d7181b203446984d6f80a61fb41e783ed1b9608746f84d578e4a355a6b5d23b1be9355e044843b0042052a057c725010e08fc00f80ae9a9337d46f083210e6a1cdc07680e31b520d9c69e82731a8709146db414b8e4a02240a58436815f1cdc3928087047608fc06681dd015d348e1e684c9022d0d0601080cc8357090c147414b89120332057c0e304ed01ae0438725047e00b423b843a80cf1c9493940398e4a032c6a4803901b203440338d811a4a487c98a939680cf00e406880d900ce032c392814b0336067405792a30682136403581ab1c223884713830b276906ae1a08b9f00d6032c033803901b202bc26c834101a24a8c0a5819d0336066436687250dae0c2c6b68e131c1a18a40d584ff2536383a0d5c14b0336032c033803901b202bc035830b1c164d340d5934e80d7032c03380af0682052c0ce8199269a031c6ef8d671bca01ac64e84cd1bc60fec64dc5ef07c901ae0338039015e4d340a5819d0332377c1a086cd0dae13fc1fd806b18391366392868f1ad21a9c6f943418072034406580af2546052c0ce819b0332019c9a686cd0dae0b5c10b84d906160d047108c9b09fe387c2668b98993702bc065803901b2034495183411c3206ac6fa4341815e052c0ce803901a2066426c854b1c360d040948e24868300e40ce80d91bf2032c0d5c0bf278102be0a5819d0336066401c80d100ce4d341a080af04d24e7c36b86cd079214143928e111ada384c69984d7243e06ac64d42698dae1b341e48505279d02be36b814b033a1b340cc83c90a0a066c01c80d101b2019c9a684d309b21d5c1858d2304d2152c0578df89a474e4c5c9d21f1a7d09a69ce8e20815f019c9a6803901a2052c0ce84d303361d5c185819909b203d41a080af1a9249441b8854b1c4e34fc31482691b7e4abc0e193228eaf3844699854b273113666a7921f1a45134e6f28d2f0a964ce21a0c6d7029606743668199079214140cd803901b2019c9a680cb0e4a1a3c9cd83410d4e4d3c6fc84d717250d0601c80d901961c94347814b033a03443538d311bf2487c9dd414b8072036406b80671b3a052c9268d9e829700e406b80d11a4e487c6d48067269a365c0a58daf0c521c946d0834106160dbc5ce8da3083a114c5c143418072035c0688d27243e36a4033934d1b2e052c6d7862901b202bc6a492510e7236846a1830b1b5a069c6b080f504d205e49a2426980a600dc0ea87570465052e01c80d701961c949bb868e8073019c6a480cb0e4a00e40a58d89237635a49cb414b807209a46a48067269a49440c080cb00a60d046ab81990336067492b920f01721dbc3b9888310b21e143d487fb104a35c46b484d30292052c6b744d38e4a35c48dd84d31ad6136407a814d06164c9c7064d6b9aee35ac70944d38e3a1c9467b8ddb2582359c6f28de701ea053465d831909a535c66b88ddf1c1635ae07a830b0299355e1a080391a92019c9a692510302032c02987251ad606a40d392571c2e355c9a391bb2702052c3c288830ede484405c414b8292052c07a830b1ad9355e70b8d6b03520d0401c80cb0e4a4e246ab8da5237648469cf92ee9b4b3694934927c9aaf4e2470b80cb00ce00e46b581a924ae069c1a08d49269a49440c080530e4a02e43b788830f0a1ea43fd92111aae46ec26c80f5029a0c2c9ba44d99ada35cc26c9382a7134e046b5c067269a35ac70b80cb0072495c56f828504d249346ec4d6b9c2e019c1348039241e0d046a4934d24a2060402980b9271249340d28d6aa7131dcc42c88250ede220c3fd878524a2060406580bf0e4a4e240a58149001a4ebc1858e0b1c2646ec9c18e0ca75f1dcc42c88250ede220c3fd8ddf2582365c6f28425087a160c2ca8de307f6123a9c4c1810f8e4e249cfc30b173d48469088dae8f8f365c6f281b50b051dde3bb80b8868300e41348d4900ce4d3492881810196031c06180530e4a1f1c0cc819b033a0b5c92b8217241e0c2c05c876f0ee6220c42c87850fa6385c1a091bb1a8a353c9cf80f5028d4e7e185871d0abe48347108cfb0a92462c19683310c46189c18e82d0a41b0c2c3928d929a9f35d42a58d729a8b389c2a58d4e86834d3410b830b0e4a386c2a58e19066210ec16683408f8f00e403380cb0e4a48340d481a724ae35149a391bb1ad24e7c09287c6a73f35dc2318d72a68f069c9cf5257a4ae0a0c1428e0b1ad2384a92bd34d1bb6377c6b48d349a8b351490681a7035200e46a48067269a49440c080cb00a61c9405c876f11061e143d49347237635a49c093af028e002c07a823324ae35da9d7d20d270206a42ba830b279636829c0c067269a4e046cb53479ae2377c70580f5268d35166a28e17275e1f1e3e38daea75f00e4065815b02ba484423192a31ab11d3e438874e9a8b48340d48067269a4f1c6a293a19a6a4f626a2d20d034e) (q (ReplayFast.packedGroup 6 0x11c44bb934d08de1072905c977269a00dc03e803900a611c49d080b90ede220c3fd920b24d3376c31386231c063832905c07d00a61d4605c8037273e1dcc42c88250ede220c3fd8977269a00dc03e80390e3a1c943a88cf70b0a188c5cf8cbb0b0613542688de106120c1c312862106e210948b3c56322cd386e6ef84f509ca359c0948de29c2f1c9470d8de51c4e46ec18593b51c4135ae3b788830ff625dc9a68d6b083b00dc03e8e271bca10747108e0386e24e0a700c18d031e38426ddc037273d25de6dd803906720d3c90580370e4a385c4bb80ef0c464d9c0668dcf15be021c4bc86291b8525de6dd80371c2e4d9c56f803906720d3c905872512ee38048dd80ef1c06033404389790c5237624bbce171b7600e419c834f241600dc36a86cd07924d9c56f85ff0bb225dc5c94e179b7600e419c834f1c2e11b47004e179b7600e419c834f1b8e1b3423886d5079217fc6dd8adf006e383a6ddcdbb01de00dc01c87251c2e4d9c3138e191c1601848dd8e0d019a495e3928087277225e270cc6271c26372270bcdbb1b9200dc36a86cd08da11c470b8e0a9b7700dc01c8dbb08ba163470c524d85a62d2a6abc45d1aad386622e8725249a4e14713846708c64d9470c524d88ba4d9a6ddcd6b006e00e46dd80ef13022614066521181de3872907c985172537460ae924e9b7711c49998dd108da36ea6e8c18d00fa014c05c877310b2209401b86d50d9a0f242ff920f1ba6161465c84cb079637442098c1ca41f00dc7078037273e1d42709c6d50d9a0f247094e2591061fea70ec087019910de04484369c331b5436687251c3a17fc65c8b9f19762604339830b197a377c392808704760aa40664dbb806e37345cf830b1bbe4d2410d8dba9a57370c9aa8d2a9c2f189c709c5ff1c1f176465c4ded9a664d546ed4ddda2fe36826e5c13b03064a746d082f1067936fe3928db7811210ea6d9c2d31b4b18a458b4da388ea16326cfc2d3163535c61a28b708283063403e81409adf11e423e8e1c806f00dc6b5c46f1aaf00e42c64d35810e1c9411f81dd25b92e4e07780cc9227132492f47519bce021c8f98dd504364e9a16ac27d050e37120a0c0f505a6497a01bd2e5006e050416a841d1c2215262a48912883b1d4403e818d08391d460688b92883b389c14287252376386c233808900a602e43b688810eca1d446fc921f08d603dc69f42d5806e05046f2808923e6374c3a882d482834b9401b8e271c42050406b80d901a236b46fc8d3f247638449aa841c99f7374c71386d50d9a1c9470d85ff0eaf17645d54141a5ca00dc71081411c221d5c489cdd31b66073a3abc0370a930b5401c8da30671050697280371c4e05049a6841da41a37920a0d2e5006e389c231807d031a014c14580b90ede220c3d48dd302823794314830b03ae08ca0a0c0371ba64b94713846300fa0634029828b0172050416ac21d1bf10506043876f11061d2c3b688810eca00dc03e80530e4a4d5411d823f1a7e09040e880330a92024420e8141002100de9728039122600dc16a8d5719f603443ab8623039d33ee01b92e512260b546ab8627050a02249c2818f00fa014c39280b90eda22043b28cfb039e37bc69a875681ef091407b4d57831e01f418580690506017c1148725237602249c2803900a61cdc05c877310b21f4c3a8832d243e45e423584d304e610dc0668bb1153a121c14c8df116fa0fb46f94d35848a11ac07bc0f70a91151606082b285ab244c01c82d50c46151216ac03725ca0b5431382850e4a244c8dd8089270a063c03e803900a602e43b68771110221c43b28cfb1b3e487c8bc846b086e10ec21e802106d603346b780ed0bb24efc6ca4d29a566371a67dc9130ea300e4311c0890e4a188a16ad2e50d9a1c9448991bb0daa17fc01b818f00fa00e418582d5175a2ebc3398bb109a711ac6ab42d589a6034416a44d39baa0a0c366872523761b542ff938500a602e43b988590fa6134a311c46b01de0d061a0843a89a72eb41048330806f4b9401c803709a64d346ed833d039e0bc491d930e89a7134c48987250112188a313cadf1c25134e01b8725122646ec9729385031e01f40298de71b86376c14484d30ea21de401c833d059a37b46b392b51bb1151690f8d70806f244c04492e5270a063c03e80530e4a134c01b805f269a085c69a80b922f211ac6ee8d290875134e04480390e4a033c06884d3047e007c8ff4037a5ca0c849998725122602249c2818f00fa014c05c876d11021d9401b85450c4708fc01692d08a9300cc04a4545a5ca4e1403e818f06424ccc02980b90eda22043b286cd0e4a244c8dd86d50bfe022410b8dc30bb22eb40a184d308d600cc07b8092806f022403e87251bce08ec11f8241005a077421c8dc1087a112c01b80951a810b3e2a58dcf03ae1c941858baf0c4e188c67d85450a92063c03e871d0ede1dcc44188590f521f4c1168331065a0c6c1674d498992046a489d2e50a96388c2a28549270a063c03e803900a636946f082851b6e244c706833d1a9202e43b78773110621643d487d31b9636fa6a4c0d701b235ac6d449139bc20c2c48b8913019a03bc6a44db7a5ca152c7118da51bc20a149c2818f00fa014c0608db70172035c06c8da91bea1acc15983591c0536de972854b1b4a378401c8e0f1c1a0cf419c8db71b9e) (ReplayFast.packedGroup 6 0x10ec6f24623806e342c6f08de708c635fc2a584250b06161428a91991bc6100c94045499bca11b4212c6d50d9a377c2ff89131a6d00366f084d11bce118c6e18057006e342c0738d7f00ba052c9288d97084a003405c80d3243a34ba26ac04301ce0174039400d9bce118c6e180570ee221c43f6800d087746e42c88ddf09920dc448983d2801b1dcc42c88250ede220c3c28de708c600dc68580e71b8637942a587c70292384c00693ae884b1b54366854908de11b44898de50bfe34da0a5c14b05060a046e4414b8ff6376a031c22d0016075c0a68dcf0a96374a01cc47d26cd00de0a5806300720cf41718d5300c600e419e82e3006e4bea0a5c14b00724854031929525d1052e26a8063006e00e436c86cd06720cf41a792f905f1018e01b806325fe04846aa4063884a00dc01c806315be017c9a6843b0296188c6d182848c471c948dd8089006e00e45cd86231b112e6e392808900722e6c31180370072014c6c08d5f24a2364406c846701721dc443887ed08d636fc1b583771b0e0fb41e684c909ae16446c74b9b806e00e402992151b0249446c880d908ce02e43b888710fda11ac6df802b06d60ddc6c383ed1a452b7e21280630e4a022401c84d50c47055c01592d080c74b94311934d18364854031497792ee35da3aecdf51bae18a46fd4623884a4b9426a80850072055c01492150e4a2e6a26ac03726f910ee9d1938d1bad109601b875d00721c94268843b1b0a189c04281570056109431492d11c191096212843b89a200e4311843b269a135464d443b8c4600dc01c8725196e2b7c04491bb08763624015815695bf1344311803909aa2b7a65bc6230072163436684d10daa0f242ff93330c4600dc01c80530e4a0a1465b841b011210ec015836b06ee47dc6c38d91251e0fb423383cf134a1fb443887710172034490f8d24996f1344311803909aa1b3436a83c90bfe00dc01c8d911afa306c07785d9010e268c06644d58e72135260dc0372715188e60d80c909a24d3464d9215018a00e40ab80290db21b3410782f70c4600dc3ae86b3230e4c3c90486292755326e01b875d007236443118d4a983700e431184d1018a00e43928adf242a055c0148b9b847e018a56fc0370eba36446be92cd1a95018e01b875d00c62b7c3148d730242356256fcd7702423572031c063259125de3148d6690d321a46b949139bce17646e1486985a62d6a3fdc2871b851356042923502ae007426a80cc8ea3107c4a444d581c203ac0bf44d188e24d9a212c03700721c946c28ddb010a49ba142c191032a35d490a8d8e84d3372431386d50d9a1c942ff8e0b0bb232da0e7c869015f1f8c3f0834c806f01a414280af006e4b9456f81cf01ee08749564037806e09a49cf842488530d145b44425815e2e6c9c28d571c2110761228a8e86134ec45f44269815e0a14972938501ee09a423384631aae0bc6392926684d3379c04391f3245d03de9368dfa815f0a1405780f725ca073c69440f7815e0a1401b807d00a61c941788977269a4e3405c876f11061e143d487fb173609a407b939f0c4e382c8dd8e0d24ae18a49c18429001a003c21e8149045e056412082451a66038c05440f784d22e6c178807d00a602bc1428977269a4e3405c876f11061fec3b688810eca00dc39283090c4e380c7068089243e11ac07b8d32861336ec134cb9b05e201f402980af050a25dc9a6938d01721dcc42c8825006e376c6ec82690ea2377c184805f07fa326a184c0370992386c2c28e1684d30c244bb934d1bb62e6c178807d00a602bc142938d01721dcc42c88250ede220c3fd805f006e00e439a826927622fa41b3917f1c2a10746a4858484d34d3403e82cd05d209a46b3859101ea244a184c977269a33dc6ed8b9b1bce0bc403e8053015e0a149c680b90ee62164412876f11061fec01b871d0e4a11bc235841d1bc216141b8842509aa13445cf8cbb0b06193418483070c4a459a5cdc97715cb1c94238933692ef02bc4bb80af15ca34d46e14ae5843a02ba4bbcdbb043a3722178c18d0306377470040af850a00dc01c872505e24b946fd89771be635ac23680af1bae18a41fe806d183525de0e78dc51bf61b5436687370e4a0f242ec85ff196e2e6c10d936b045218a41158df515ca487c13942f1850a0bc46f9846d12ed136623683fd09290bc61428dcb006e13649a682f09b970a142388977806e00e44bb4d6b8e4a49aa694c21d1a5125de05782f089b30f2436686d50bfe37147078dfa85e34d3c5cf4285806e00e44bb805f050a1174907428592ee00e4142818d1b9648ec8bf8e00850b25dc9a6805f051a00dc09d80390e721c941428d6b24760cf4178920b09b22b7c98780ef0c460334041897902f618a44528da902ba34f2905c46d266135ae1428977269a017c01b8039241e1d462a4939f08da382a2a4c46d1bbd0a164bb803700721d4419e82f124164d9c56f82851ad616342a4520b8ea225dc01c833d05e200dc2388adf050a35ac23785489ad70f2436686d70aea14149e242858ea225dc01c833d05e24d3401b807d00a6359c31182851ae602e47018e250edd1d464bb934d006e01f401c805324164d9c9d080b90ede220c3fd92691ad601f40298977269a482c9b393a10ea1482e4bb934d00fa014c9058471274202e494d846f1c214a6e3b788830ff6))) (q (ReplayFast.packedGroup 6 0x1da639a800d06ce10a431187390e6e09cc0bd876906161de43bd854b1b5a350c69f477b96d22a3c1a282451a4d1de66ce8d311bf205742a589f68ed3375c6978d971bca05741a2854b141910a601b8d0b1a1a34148c2830b08511d4e02191948e97090494181591ab603cc0a346238086016c95844238e6e09cc6988d3f0a962a3c178d299002301148ca400d806e1b6436687250dae00340618181002236146c58d031afa020402b828709a22b7c6c8934926aa08ec11f84631af634941208019007a0bc401c80d3276635e42ba8199234a0bec6af8d8d09fe0b4c2668b4885e300dc681843f22f6361a008c00d002200dc68880bf018e1b649904217808a470a04ac0432385004604a8011006e4ae468b409589a24ccc008800d01861ce436c86cd0e4a025417d8217033a0bc49a49355047e05ec3a9807d006e1c946848d011a3e34146838cfd00ae0b4c231803d02ba034c4f49287083e278a178c00d042e067436c86cd012a0bec2688011017e031c17883ff05ae1b6436682fb0e721c940bd84230616188c31492bd13fd188e6ea8daf1a8235dc169815d13b9108e6e18d2f1ace365c169815d13d9085e36c86cd012a0bec2688011079200340618725042e08fc3a98269806e342468091852499085e10b830b0846188a10bcdc31ace0b4c10b409589a200441e4800d017e030c3928199034e02541ff92810e960064021823f04d11d2e05f80c700e509a6134830b273e1c942a58d451b5a34fc314815d13fd188e3928b17162618a46a242699a5e365c6e88de4812b00dc39c91851a3a34149cf8d0b26aa05ec6e88cfc811b00dc8c2939f1a15004603e800d0302032c93a936724fa4ccc0468e0d1b92189c70592f506e2176404a8d6d01ea09a43148ddb1bda4d246dc803d00221d2c441876f0fd602e493880d31c0d09a63668dc901964d9c3138e0b0bb21b542ff87390e4a09a45d5854b028638445318145833a05e204acdc901964d9c3138e0b0bb21b3436a85ff0e72041c0cc93cd1b42152c13486291bb637b49aa815d02f6292a046c6cd001a032c9b386d50bfe1b640468dcf1c464a4c3b480cb26ce388c94986cd0daa17fc39c81991c0a32e418581431bc229949aa817a811b003406593670d9a1b542ff927500fa02fc06380c30e721b64392809505f602340ce86230ef208a49a49355047608fc0bd824103a21dec3c38dcd1aca36546958db106e203d40ae803d01a600440a280908f0f00dc16987ed1a011dee01b877b0fda34223bdc7ed006e345467e8d050bb205744f347798d9a1b542ff87ed05e1188e36686d50bfe00dc3f68d1e811b00340659367017e031c06187250c46052c212808d047d1da617d886889ab0c2c6d242f1806e342c18582f0812b0034065936701861c940d3814b0c460254212c4251bc900360068725010e08fc00f874f09a91d4e073801f00321014039474f81de11b40664095812a08fa26ac00d0e4a021c11f801f09a21354073808c89ab052c167c0ef050b11bc066409581ce02520a5c6cd0daa17fc01b8d091a3e34548c28e0e828b1d3c3b44095803e023600c806e80734a1404a400d8daa1b34392800d00722b7c0c6818b1c0238346e48ddb0c4e35b48dc86290bfe382c13485d9028a2eaa01cc08d1b0a00e4142408d80723802006d251006e1cdc392800d09a22b7c16787c700c202346888e0d0c4e039c3148dff02960ffc0398045008649fc95e82751b7234cc12389d48297039c1ac8c1b038d023636c86cd05f60c2c0468dcf1b3e35ca046c6d90d9a0bec0a583c906160bc4073808d09aa0b4c9068d7688474e7c116c54b1a9e0b4c6e9408d86161c9446d88dd16262c5c210854b12ee18a421180f51baa389c6b781d70b2213240a0810f0ef61de442c88710ea61eac3c38011045a051c018808d048205640518d408f8f0b3c2688adf0d9a00dc36a87250bfe1f1c6888e0d1b92382c313805b01ce17643148c9b04d11f1e36684d10daa17fc1678adf0db2003417d830b0f8e373c6b98e2325260b4c58a47c7859e134456f917d0c4513569068dd485e300dc3928d091a0236cc68f42cf89a22b7c36c86cd001a0bec0a580371a16376c6f08dc31ace379c02d80e705a6118c16783c9042e11e42c884c9028245fc1ff8d9701a634bc16bc04300e5085e10b8b4a859f1b543668ddf0bfe244c5ad400d801a134456f87570ff6039c5cd82cf0f8e4a2c8d042cf801a134456f87fb173646e41e4875701ce052c39282cf1c1a368416b86270c520ffc94084d5149a057469942cfa3720f2456f9251196e48346e78da905e2015c9c2939f059e0ffc05c84d501a634f265bd1b9079235149cf47c780ba1b6436687c697371b3436a85ff0eae039c02e8725173638346e48e0b0c4e38642ec862919372eac0a18a63183749fc0374b9b861638142c6862386161c946c986231c4d2b7e9c38cf28ff70034268846f08da1fec706830b1c091fee3fd8e111c4e0c2c3148cfa8ff7152c9cf82690c52189a3f6c6b3082e185c8fe80728eaf00dc36a86cd0e4a34246888d171a3e0c2c3148b9d230a46e42ff87571a291f1e1ac82f50ee3045400b91f88eb3152c01b939f1a21188e2a5939e801b1344006917f006e342c0738d7f00ba37943ac8424887737846f384631b86015c3b8877310e221643f688250c46) (q (ReplayFast.packedGroup 6 0xb5e02f819905d20452046c22d001a4d348bf808c84d3116c0b0843f138d018e16b806301d6017c15882690032084430480768613066406642d780be01148fc42d5806e0d64687426981d6498a116c00d269a017c01b87370e4a08b41348d111c1a37bc6ed8ae50c4e18a407482d500e60114021927f04e24a6495e89d485ab00dc20b8d1084d31cd41168367001a4d341348df51b5237841a288de84d30034116873506ce09a416b830b05aa017c95f42f183b6080a16bc0e90e6a0d9c9a6805f1bae365c1a2830907fe0b5c1788d9686134d346eb8d97068a4f0c6f2846f01d2017c36686d70612010c2c3858d034e468c28043099bae365c1a282f18e7205ec2118d2e85ab1ce439b8725008649fc02392bd08b627dc4ff841f13e509a69a680370e4a343421482f108fa49ca116c00d006e09a41168d1084d3003401b8269045a345a134c4d1001a08b413442d187ae1402134d34d006e347c9068d0a8477039c90e422d81ce4d3439b8217045a09d49bd422d81ce017c90e41c1a58608ca0a5c47b1ad1018e90e8274801b018c6be800d1b0200dc68180e90432496c6bd4063801a018c0a58dc91bde00dc6888011043236e20a5c063001a383403e8da103064b949778def1b42036c6e4805704f602e43b788830f52189c01b8d1100b603a420b81c100e6376c00a814a838309ec01b8d1100b6075c314822f048609146dc8d33008a4ac20a5c0e900b61cdc392841724b601cc00c804304ee08f207bc05b008a01ca038c0192561018e07b917f01ee003401b80631a2e070401b8d17002208b2031c14b01ee003401b806300e234740e0c0e500b6021c392801105a201ba038c6d90d9a152c18482fb03321e1c033c0df0399018e006806701ee01c40a582690db21b34392808d038237941858629083a1db45ce92f10476018a0e0c0f702961b64366854b273e0c246e181c10477066417d4071847601c2134c0371a3e0b546fd414b81ee003401b814b1a2e373c6fa8011043236f2116cdbd1bea1cdc6f0827106164e3a0a5c735001a0d8c07b8067045a1e1c3a9814b05fa09a40cc8061010e1b643928115005208f413282c885ab004426a423b810e00dc3928d0d01ca004411d82d18032010c99e823c847700dc8c88d0c845b003407b803700e208b40e08d091b861074031939e845b003407b86d90d9a1cdc05f819903860bec1168269002209c494141c1801a019c07b80710382118c36c86cd04760b4417d875304d10b4607b84630476037c0418067001a1c9402e80cd0a921d5c185862900c62e7211dc057001a03dc038806705aa063403e8037045a10746978d0b084a0354072846d087602e20e0c0370e6e347c6f3935d1c4e00442a582711b82090c547407180e2375a07bc067001a0b5436c86cd0e6a0d9c3ac80f71b9e37d46d48057068a036c0e08e21034e0bec3bd8d7281ef1d640618735001a0d9c033872501ee15d40d3842104761e1c13282d11b2a4aec6ce42d18db21b3417d83090a8e153438e8343068a4bcc26a86250c421d7467a8d6516460b441838b768ebb086459182d31ac513566ea82191b810d0e36c86cd05f60c242a68dc519f24dcc591834325e245a458d8309028627b40508b3288431b6436682fb0e6a0d9c16a87250eba10846ca8d971b5e358416984d488430c240c6807d068a036c979842112ee015405c877310b21f4c3b486291b861dee1698b228ed306346ea8de705a64eb23aec7250eba4d3c9b840f78e6a00341b380670f8e37146ce80f71bf2015c3b4476d8e4a2da45b8854b0c52389a3acc735001a0d9c03382d50eb2373c6fa8da900ae0d1406d81c122fa38820e0c0371a2e016c6d4818d00fa1ce49c280b917d22ddc3b681431102286c3cb927f02f6070406e85952346387a3acc00d0eb21dec8be87c78e6a00341b380670f8e188c01b8d05230a4f223e3c73506ce1ce40bd87ed068a247c3e347ed8e7205ec6d692bd249d1f1e1a287c708c61da42118d3e8f8f389c6a0854b02ba28323bdc77b0f0f021c39b8725247e08ea3b4c2d5031a01f42a58be9037e06ec2c180b9263220923acd17d0ed1108e0ae8a1a85e300dc3928d1f1a163414314830b1ae1019e006872500ce021c11f81dd003e006417880bf01961a4c347875908461d2a3acc01f003200dc2118d0c85e31cdc3928087047608fc0ee8277003e006417892b10e9700dc9628d0885e300dc68680dd25a908b6006822d083a01c2116c73704e61b6436682fb006e342c6eb8dc31bca359c2a582d305e229ea033c22d0196019a211c60900e508b60068037045a345c6f0830b08461d4c6f08df50e6e09cc69e82451539108e6f0830b1bea1cd41b38da9068a2dda116c00d0f0e45fc3e38071083a1d4c211406380860c2c076917f05aa06342a5806311061f3c95491a500b603b48bf82d5031a1b3436b833f275a0b34915822c80c701f43c287a90e96018a211d17f006e1d6468e441d8616003416a818d00fa1cdc3928273083a108c12280d5151e22ec54b854b0842374c05c81d726dd107601b9185083a33f2038c30b01da45fc01b87370dae34346fc805b0a96242400882711b6a2a3c1238d310086029c038917b234a47bc6a88df11bee12c45c347c7806e342c07681c924fe46523c3c4710b1a1da23bdc0370c4634323bcc7730171) (ReplayFast.packedGroup 6 0x1f40eb80b92106036c2108f55048a057411787ad104e1dac0488031006600fc3b98ec4884344143bd84d0817343bc0eb905300fa441413d8fbf01723d5406a82450076058499740b989aa0174310406f883a01bc05c8421209643048738f4d00fa0634143830b03ae08cc3d688270f161da43b887ec884310843fd85470a92075c10e878984fa3a0c3c48e368a8f01f413e90bb1d3e417c79d830b01b2057401982450a8d10863e884210ff71e5c8204421833209f402e818d0616108408a827d03ae03c4212821d0fa739340b08e36884301fc79d8fa7048a03cc0b082310842051a05cc41d0172412c86090e700fa0634185828703ae08cc3d688270f161f4c3f6d0711f6a1f5603e80f302b6051a3e9c05d03320454078876e817301bc05c87d18a9242ea3e7c5b5005d1ed643387b4817301bc05c87cf0f2e1f4413e81d701e610940ad821d1d051f4610e8e4c8f9f3a7c3e3d05f0f5304ac7d340b980de107405c81d7033209f402e811501e21dbc3cbc21d1ce51e161ae87410cd6080a3b7c0df26b6109205cc06f083a3a7c820819900ba0454078830b031a036402980df00fe09f4041879702b2051c3c288830ede02e422e80cc8f2f037c0e4406f883a01bc82590c121ce01f40c6830b050e075c11987ad104e1e2c3bd8f4d0ed21dc4838815d084a03cc7da477180ba066408a476980fa03c40a381611f6901be20e87690ece01743b8877b00de086481c8045257d1e2606a824502ba0002037c27d03ae1e2402e8219022a02fc0378759008a10940798f9c8f1303c421287598eb205740ad8ef2800301fc18582330f5a209c3b58425000202423c3c24504863cd2212c07f031a0c2c21281468ed309f485d904100fe0634185877120be036c3bd8f3b048a057411887ad104e1dac3c587688ef7010c02e92b08ee301740cc87708a8f4cb4118441d883a151c86a910520a643bc13d807d03ae1d7484180db0c463d54122815d045e1eb4413876b012200c43bac03f0ee745ec898475d8ea63d543ae876d802242aa3aec27b00fa075c122822f0f5a209c3b580d5007a02440b08fbe8c43010c8fc45478a8e412c86090e7201601f40c6830b050e075c16986208a8f188c2a3875d0ecf086492990988ebb09f403f81d70eba3f6c782818d0616035412282330f5a209c3b5878b0ece3fac0ae8769812200040a34767802208647f9475d83ae01fc13e819105a61d5c3ae8f1b205e09141a2822f0f52220c3e7832e8ebb0b4c0c881d700fe09f418580f504661ea43d68883104e1f3c3c593ad028e0d143accf2d02c23e5a3abc7570432465402290388eaf0b4c0c881d700fe09f418586208a8f09f485d90411ff63cec03f818d061603d412282310f5a209c3c5814702c23e9a20ec41d0a8d10a603e8428883b107474f843b1ff51c7603f8083046608c40ea8241251a424a2c0c581021e1df416b83308b0316043e88330887704847d3441d883a10ea312c07d02b218940a346278d421252312c0f31ee110ee21d828700fa0634312854921cd0f9e03083e68c4b0c2c0eb8621846615369af87a88a9308747534547a1aa135688284d1843a3b1221dce73043a412a214c14d084b108411944238cc609ca210d33b0f111076169900b043a399216bc8270fa909a687f822d843a3ae20abd0cb02a70b4c80a407180e248da0a5c7d7100101c60068063869e4de419c400d80c60034042803700e2065c0ab801d002e47e468b8d110102065c91a81592496485401b8d0d1a024b1c67e8cff04fa01540c8803b029602443b388830ede02e4230917f1a39052e01b8241048a4bb46854071801a01c4134805b0e7201bc95880bf045901c690a803725c1018e031805f001a485404286d90d9a01c40cb80eb02ae00a410782f706b24ca2038c063001a01c401b8d1104d2017c8e0407180c64d3402f800d242a04ec36c86cd0e6a1cdc16b836505ee054c0a79203041e09d4038814a85af018c02f800d02760b5c0a7820f003200a48fb80bf00de052e031934d02950b5e03182d701ce0034134926285af018c9a6800d242a00dc3928d171a0a34046858081030e015414184d11a3e118c31480ef05fa0acc5fd86950cfe216c4138775037602e2031c00d010a018c0cb815700520b5c392823e85af003403192150db21b3417d8085032e055c00b801d02760b5c0a74343806e343a16bc0eb00de052e01b8d171a1618a42688d1e80c70034031803702963442134c0850e724c7a116c17f2469018e00692150db21b3417d80630297039c02d80850e7201bc90e80172639023602a80571ac9018e09d814f242a00dc6848d171a0a340402b82870102061c16984d11a3e118c3148d0b25da4d249aa82411a0e33f4069803d0072107c5a5400d801a4d340318d8b15be052c6c4805908be02341168d811b0a360c01b8d0301ca4d346bf828324a2017c008806f1af6005c0188043008e090c16b8d251b0e357c06a843f032200e2116d34d1b0a35e40c38d7f0506360406d8345006e340c9298d810296362402c934d1afe49446bd82430bd24b7a046c063001a4d342688ade80c70234006822d00c637bc01b8d1101ca4d346ed8e0d00be1ce439b801100de36e4138804324fe011c1218d551a6609a47044063806e3444072934d00be1cdc031408d845a023436c80110591))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c02b81d7043208747398b9b04d109b613687409737036c73981831d22012413c807f10023934096811f1daa399417281a52436046c01480fd01f613a427784ed0dc23b5c76785cd08ca2e6c1014cb7805a0f0a5d5c1df04052e6e12092d6962f01bc82047d389ae043a3c3c8270cfd09a603781d704f200041348b17043a08640eb82790f0e3d447dd824501aa058401d85488f0f09e43c3822f26da1dac3e980d515bf38dc9298f348fa71f4c8ca801113ee00c45d58f348f0f09143c380111c6d09a610e8adf17361d4c1344c9b8336073260dc2cd24bd2eae0ac8090973b11ec1ba83e08a9b153408a4b179e5a091406a8b169737037c94f4b17845e4db43b58f2d0eb22c5c7cb47d39c6e1f4c58b8e4c970f1f843994b698336071a58bc03b01212b7e3118e828f53194442a47a7814e15c40bc47898cc21d023bac1e10b8d153607d82c680df01bc82f854d0f523a7a2a6c27901b6188c79d824502ba153238ec0e308a6029a2a6c03d24a6424a01ec03d03aa1526048932b045d01be13c800100de3cec12280d50a923a7c865835103363e9c19a82e502423fea2a4cfa702c200ec04887650f4e08bc0ea80112125134607681c888771ccc3f0834880df00040378fa721960b943a98ffb02423a7a118c37b06f21b82037c001242e432a000c06f059a08c4000854c8663058421d4001846200043b3854880030cc4118827b09a201bc16681d715be1eac9bf80010e3a414a000c23100de0b340eb827b09a22b7c10e821926da1dac3d5937f066200043c48ec480032c5c06a82450002420c855815d008a1dd4048400181aa09143ac8000962f3cb47aa834514992b7e1178adf048a3c6a198c23106622c5610c821d213200447534b1381da123a572c80b11191db624e838f09651d76276875788020f92198c23109a201bc16683310eae086410e9039002239ca3abc1d704f62b7c3d5937f043208743ab876d1d891d5e10e821903ae293419f829305361d5c71b87d300011d5e8d0919502b201140008f34866308c4268806f059a0cc48298fdb0eae1e5a198c1d704f62b7c3d5937f043a0cc43ae8ec4866309ec185818d06612b7e119822f061609147aa44d1846201bc26882cd0a9b4414825818d21ce0c2c14181d70a991346311823109a21522547c7190c351346118862309a201ba38ed02f068a061c19744d189a20b3438e478b81e6393238ec1d704f60874739830b031a15362a68232887703cc212423180de0b3482090d5217643041858283031a10ec79d82450a9a08c221dd0d52176430403782cd0c463a7c3e38fa720820c2c0c6843b1ff6066438e8159050603cc0a393530f160a4c9b682308e3b037c14181c70e3a0cfc3d5937f065516060ca85808007020400140018506000201cc07b007129ee069928694c701848d9442585061092449c07f268522460408e02911f11a42c24141850e0502444c46124e1221e03091f4910315c48de487981d60aca3a7c0610e9d21ae01b91848c5f1c7c317462d8e3e18b2315c71f0c55154e39085528a9f1c842a745c58dca17122e3c6e50b8d051e03e8146845f01fc117414980fa05220a6c07d02990f3e02c83ce812301ec04844278102109a1e6c05907990f4e02c83d287a301641e8420b80ae082a087c055021d024e03d8092896f1b9c25b44b58dce12d2119c07f046510ae040842a8e131b8c38445558e4215522a8c7210aa1219e390915686271c8c18943118e460c42187c723061d1c36371870c89671b9c259423180fe08c242ed14f2299216e18d91408b931b942e445c18dca17022e1c6e50b85211e43c8846903721e440d47f390f21fca3e0c8790f811e8643c87a0907b21e441e48559112221a402c88910091ec644487b08f1f22243c7483591024ea23fcc88110a91f8e44087f88fc31f8c3f047cd8fc61f323dbc7e30f6d1e963f187a48f2b1f8c3ca47838fc61e0a419c8351065205641a8814901720d440547f7906a1fda3c9c8350f25214643388509093219c424480990ce20223fac8670fe920fe433883e90b3224c4354845912621123ebc7d710b920a63eb8828904f209c42d482590b22092399c8910e6522364478732910f221c3994885910a1cca445c88d0e6521be44587328d9721bc365486b90d61b2a526c30b031a0a0c19547d583061f52525c721268127de0cd92da93d315bc8f049e38df247b24bbc0ed231910ce04484328157020c05540a78106029a107c05f041d10d604484348873022421c463f8e4a18fa109c05f0425084602f8210842b017c10a423f810e08fa11bc087046d247e0439164847b021c11e46438e4a190a1f0c06107c1045602e81148237017408d411d80ba047203bc05b00ed029604180a48147020c05140a9810602a208cc05d0231045e02e81168c831c9432046458e4a191231ec7250c7901ce02d807282a302140a84155810a05521f1c06107c50f9603083e487bf01841ef4071883601c2489c037256d24261be91aa91bf01148c448db808e464a45dc05f228d220e01b8d1e90e300dc68e4869806e346a400c0371a2d1fee01b8d148fdb00dc68947ad806e34323bdc0371a151dce01b8d088ed300dc6834621806e34122a3c0371a01135601b8cfe884300dc67e441d806e340a05cc0371a2101be20e806f21aa441482990ef04f6) (q (ReplayFast.packedGroup 6 0x2840bf4d818b42170a6bdc7450e8135e636687409aef19743a04d7581c6124a6b9c37d07c135c641e884e9adf065c95443c78e861d021dfc3bf00360f1a6b6c88b1ad71d7c34d4d6981c6029a6b3c04b089a0ddc1e04d658dba17526b1c815111935862ac85988f57192c3d54d5fa5ee20ec2e086c5096535760fe82c89ab71c042824d598e020bda6abc3b11aab12842614d53894213026a5c3b70ba935062d4863c8f271e4c4464d37905a165a698c81510fa1c1a408c811096934763a387409a274c0c25a86bd0e0d344632984429a1b0edc2624d0b8b5a16ac01747ef8aca1fba683c51f02fe06b42ce478b8ab61e2a682d3250691096614c825899eb155c3a04c9b9a9a1c1a411c80910451eae040807f0f552916981884e8fdf01f403d87cf863a1f1e0dc816a8f57168c317478b893a15523b7c08301be03323b3c04b01491d4e94887ea8d5b067407682848c4b015426b88890fde043a1a2c5af0c790cae13e834526020b5c19545f781aa10fc01f80388be317c488683f1221117c61f683ef221516067af85d91ead152602180a4881719bc22d423b81fe0542116c0e7008e102a0a9c19f0229025610182bb058d00f632f822c8003000401e8d291d4e02543b39066812b43ac6948ea71f5a048480180eb1a6100f601e8069007a00040a980951ce640bc02d80d304763c6a04ac153007a1f1c00081d71a8202520a9c549209e152401e80cf0f8e00042c08153033217c41aa81cc8be3355475c45819a6e3ae48d280431a2515269b080008467105403b4153a24a3eec0919014807b00f40a98233205e04ac7c2423382a600f43e38233000110a60d4858e866316dc3e7432d8be217dc37042338502075c214832d04664da40eb805726f2341c2c081c108ba03bc214805d0a9204ac1988f2d010603322a4cd070b02070422e84291f2e04c47e586250ea613b41fd85488c4b13a42c44233865a0d3c119432d9f7604ac83d4233867e341c2c0830b04661eac9bf832c8b033efc0959082885310a47f5812b1ee110a609081251f2d054e01e800102a63e140758121209e34c47ed4153800200f40a987c6884b16e43704153884a1ab40cc9239084a1ab40cc862501d60a040eb8057222e0c2c0c681c1046611743d5925d02a61604688415383ae054c688442581d60d6464d835901d607340eb81810332067421480f30242406c2128159039510a614081d700ae01fc7df8f7108523f323a9cfbf1f9a3f1c0c6846503811ab6312901482a7075c140830b04661eac9bf818d067e0cac0a98fbb033203cc3b7462582423eea2c0c083038e033402e8624807b1f1c0eb80010b0200f404a8e72842f15bc3a040959d063934682811f1a1a1e2a01ec7c70502000404a82170502075c3a9821701ce016c11d919100ee1d640bb801507fe105468e803d1a960d3c6858cf5056613f435386ad0c82295428a8a44807b3d6c01e90b29a9f188c0bb4cfd8ae2029a3a9c6230eb2354a2c0c7c70ea60002214c30b01ea0b4c2c084288ea71d4c9b08eb88ea71d4c9b0904e8ea7085c14081d71aae0564075875319fa353a6abd36103960d546aac6231a25354e7a8803d214d353e68e8d4b9eaa00f48554d1d884a3474079803d1de51f1e6a58e9f1a9e1f1a6a8c38106fe1b826a7c0011a963a7c7d380eb0242432c6988ffa838301fc141830b0381352e00082172126075407390411f4e03cc6a5905f023e056c8658ffb084a342c86a4d4b8002085c8498fa72082075407387531e760cc467e90d49a9311540ba80a482af055c88b4d4586be1d026a1c46d07c135060678d269a7f128425f4d3786aa326a69ac35b0e8134ce24e854e9a630d649b14d2b85720b12694c0e71a4f105c03b4d2581de4ca2691c47907cd347e02e81a50199347679a83311f39346e0d381149a2f19843214d15a3b60d1a689d11703ae34467a883311f75343e32188a89a1b39949b48eb89a17486c00b919099fb0d5467e4095a05e025478d8d0b02ca3e12685c03d042e40e2684c6a305611e2e762878b08490c2602e83089a0f06340c190829a0b3a0c0ad8e4c9a071ad435687409a03199c3a04cff8ada1d020a3c30b031a051a67ec011055a0acc334827499f309ac32186dd058d33d60d482ce962b06a48cf4adf8d221a3c4fbc5af0c851f4629884a123dd00c634380cc8003000401890fe8a93045c01583de8063000401890ea84d308c41e2422d8b52190a037c65d0c8500c6000904f00de075c13d8031048a0004134815d162a152401f8eb923f6447a018c0011ea201bc00086230459000600087d10062439c918907113ee33d475749f79e9a4304140904b20e20574069803d24a6428201ec24700791e5e0cd92a88a9300cc068854880631f44037827b0f2e00c48248f1b03ae3e1406d8165007627da018c21d00611d9e0958fac806300c43b38ea68063075c13d821915be00c49718cf899f715b42604adf962a2b7a67cce370076393258ac0db02ba27de12285488f2f01bc13d87d100022c548248f1b205e091406a8797002227dc81c815900792c560378269162a419a679c719060901be820806f21751f4600086230fa23abc6798cf520e133de23683de99eb04ac7da4cf3a432402c0908fb4962f11b424746af8d5e1aa43a047d18c462c5c3e84b9b817e0ce258bc6230002) (ReplayFast.packedGroup 6 0x1d6428f88cb127e1bbc383887510aa19644cf493f9bca041468948cb8a3e15940ac8907004a083c0448087007a0c5c3718723010a454443a88550c9e232c30089a11bae082481e48c9862e1b8c391887d111a45446f248ab9f1e3df40ae8eea912b22540a18895018602ec04288c90f0b07240da90268eb3377418189bd0f0a1d6446c8907127e22ac012820f06b20d3c14688fd1c1e265432386ef12f5265637780890106021c13a81ef0e1221d441d8941114e19442e18df90b3e343a47ec083010e19b46fa48ab804a083c1ac834f121e23f4041808502ee22ac4a0ce011baa0c2c704493f8106021c139826f0c8e1cfc33786630cda07bc39186e31c1a24fc35d86ef11ca23d444c85c3063215ac0f0493f8e461c2443a883b128237e449f8995114d250639188a91282265618c899492171bbc8b14759860626f446e86ef0eb222fe43a87088eb31e1445f8ddd060626f446e8e0f11361bbc0418087004a021441d820f0e1221ec3d1875f0eb207bc4858273051a0d3c1ac82211baa38241698e1902b6058477e490f8106021c1538e049217191c331866d121a37e448547599c1e226c0448083010e09bc13a828d069e0d6415386470cc63804704890f121a1d6431486989c3706d4296859c9c1f020c043808502ee05f41ac8dcb8e7e09ca3c2c785122d342604180850ade05f2168c6fd05a1269e41393008f0b0c0c4de8ddd134e1e1444fc0c30176072470d47858f0a1cfc6ee8303137a269c012820f048202ec04480870456227c1a78dcb1c1e34243204e0f91f222a46eb8e09810602147048dd4913f1e1439e8ddd060626f44d380c31d72030c05d81c88f0b377418189bd134e0c5c39182411d5e022400a8087004a227c1ac91951c4e39bc1158efb0f0a383a737c025041e021c042903b208608747374e27802a46541ac89a7004a083c0438e271ce63b5c7888e95043e42da788c21b04323a9276bc025041e021c8479097043a3a2a739c35d0e82005401282410ba2080a713c35106b20c5c39182410112020c00a8087004a08ac1858e271dae1e16101803d11f222a437787849c4f091c1218f4a8f0b0d743a0864701120054043802504061e1401e8941132b15ac767489f9bba0c0c4de89a71d5e265444f8e1b9c0222d26b5c29712f71c246b5887a913f090405d822b1c4e386c4bd82b1113d386e1158dd6913f25ec44f86ef1c3622624bdc7471aed227e0448087007a03144bd889f0cc237ca44fc89f028624ea4bdc65b1ce625ec4ba4f0b8dbe0b22713c089002a021c0128203007a375a4cac2410176022400a8087004a0214785822b132a3bec7078203007a4644454898b036a3f3c7bb81211cd9265612080bb01060054012808506b60ac43a086670cba19944a088a90406389c4ca4f0b810e02147ea8087010a409408f8f7a9df7020c042824704863c4276bcf33048a427a767c6e3252d3b1645289790456380275cc33d06cd38060438e011d7205740b08f8a9d73380404180871dce056c7914eaf8186022419e800c92f7020c73988a512f6023c14b81f31e6139ce18b87230dc6157494b4e27811e07cc7854dd79bae22a24d3c083010a269c739857102f9344e2b08d12934f009410783170e4609043718083010a196c7138e0d0e7e15bc74f817706a2269c757851f10de4c0c38386ef120d3abe044808711e625cc708898a934f022400a8087004a269a689c6e30a3e223443788151a253a7e37188e9129e3a466a691709c4f020c0428e269ce70c5c39186e301060214472893d22e24c0c6f8886f1c4f155c0be4df18112021c32786591be1388e20f854e9c43148470fc49d0969386e0a188ee9c333d8c76e815d1ec9385e37a91d49c2b126c28784b49c2715a437a810d0a1e041426e91cf09693846115841f21de400c16990ba9c1f020c04380851e1640d412290369c1b020c042817c9c1338241698f631f9e059477d4e0b8bbe1b82704c083010a408c7bc81651e19381e445875f0d2d381633482729c07222c41f85c09c03020c04380851e1e40940b28f7a9bdf37bc4834df79bee09ca6fcc5a30b8537de05d82b29beb07f413a4df395be19026f8c941007a24fa6ebc14312f1269e01e86430406233636e82c8919723344d3865511952336324864f1199375604180851baa375a6f3c6ef1bcd37566ea8f9102c23c9a6f7c3231249375e6eb90289bdb020c04290271e2605947be4de785b61c1c3b1c76310fd379604480870c9e196447c803d11e9378e474851f11e537863b084b49bbf1be438d4ddd8046030c08a4ddb8ebe222a408c81110dd358e6b184b29bb320ec42a86c10b85375e7bf81651e2937560ad815d1dd9374e0b08f2e9ba3078c10841eb8096029a0f4c1e903d61b826e7d1450a2615dc6e6c81f105a16626e5c0eb06b20ab26e4c46306e217641e943d18bb20f426e2c19b0199370e23d83e49b831acc23684909b7b097c6ddc1dd046d36e63288d809b6b17246d9d1610e11367e02e8d9e8b8f168c2e34db1809a09a26d7c6991b5b1d7c43d4da99dea04a476e4da5843a3b926d0c21d1ff9367e03084fc9b3b09ec13f8faa9b2f20cc4464d958cc218fa6c9c0ff23ed363e026802e9b1b16c437f86e08f330a0c0eb82d30f32082a6c3c5d50cd619b4055411d833e03e408e4d7388e635ca6c2c5711b07))) (q (ReplayFast.packedGroup 6 0x257c6eb8ddf1db2261c48e80c7017a016c0df81cd1d0d261e02e805b1cd20c044758127130e0d447434ddf92f225a46eb805d00c213f46ef830111d601b410489270c16258a6efc05d12f2018427e895f123a377c06380bd00ba06fc0e68fee9bbf01744bc806109fa24744af80c7017a07340df81292119375e02e805f00b6439475181291ffd25a602d89b51d7a25e44da89689bab032405e849492d3017403084fd00be44a48919019219e0fbc267892712d21bdc37d8d6592c608244754969a2520184891805d2032133c27e871b0c261d144b4891d1a4a0a748814d139d76049c72e4979936a25e2572cadf15ca391402e805b1a1f047c72e4ae580ba2b7c02d8e7a95bf2b7c092812b1ed52b7e7c781211fc527de1059213021d26d606480c70b19232606480bd1191265605e80c9092a123c35988810d5d25e6209871912f2032405e84950d66265410e9102932b016c75e498b80ba016c7348e87023e39424c3c05d00b639a41698ec892f3031c05e805f00ba016c7518fff024a433c8318303039925d689185d92259246649581bf123125c610e821b2139259e33681fd12cb3594162496180be017415c82f8852b032405e862683db1b6c36f81ec8087010c14a440f808e103a3fec01b0042009c016914b09851f9e3f387fc92bb46bc1f0495388f60f82322c5af0c89254606580c1039925361bb8432929709fc06a927a9283079c107414d8a9605323d7c18b01ea043a1c2c3850dc119f6140820a852b0374039422f80b21764040862903ae0a5411787af25121f5c9a8829f0cf90a5614b8295134e19f249fc1bf12533414386443588ee18d41c28434922f017c10880250199241e43a883b0b8123e625088f78e021b82477c65711dd23d61ca88f38b461702477c3910b8123a632885610a3a0e546af48e58882202c42048e1857a0b2246cc56315ca450a463c6730b4a18aa462c66f014209ca452c3a5076a00ba450c659063607cc149825c9097012c055470f8112021c4fb46cb8eb2000445088a50e8a1c3c47b884b11ea1b2c2d086510106021c6dc85c103de09d433782c511ca1b4c1c883970e36238429b88e88d97000445088a50e1e212c47a865111ee1b2c3a2883b10c21d64061833d06c60a3434c484b91fa0002387c00111fa22843a28001121e1d64387894f0c2d1c3e6ee87590e1e245c0618087010a259408690011fae0c2c19e90108e1f000447e82090eb20004450884b118a000448780c50d1a1d6448b88a1114a00941078ddd0186009c04386f907ce0cf438788d9135e231c33990bc91b33fdc86d90d321ae19cc2678966918f021418590cd12e23f4c267903e918b243c3a2871b0826185a454c8a91085212e10486f30112020c04386630c8609cc13a86410b3e0a340f786710bb6212c454c7a50441229648789b49143000448788fd0c29225685c90cb0c5243423c2c83d10c51b2e04480870ce219cc47c86630c81092e37185290aca326a000c001122d055e2b481051c290006000824b137900063ac80c501761d14479800102ae22543658ddf129e1e14247489f83e61722365c7590e8a23cc0008157112a1c8c75788c512c2252c18b889f0a421b2a44fc64722d624fa365c5610dce020c04288ef0d9522563a280c50186020c04380850ade278c0bd88c50b123d4c82890ed0616091488d83552205055e47987450eb2031406180bb02ae22844a781c9092a1d46359836882af23644838ddd018602ec0e4833d1281000647987450eb2030c05d8089004e005404381570ea200044b988a512ba25e44f1894f007a25340e48929078a25d40da8105072a3e4a000c8d9011202140438001018602ec00a854b039237b4454803d012a0b2a3a8c61f0ea22254115889e8ea3030c05d88c703923b120abc95312a215c43ac88d9120e37740618089067a055c4d787511309254e4a8873f0eb21d140618089010e19044c386a312a5261e0628089010e2b7a4a8c7451d5e1d044a8875901861aac4a9c33d06c525463a28759018602ec19e82b106c5253e29a8dde91e723cc4a789068f0b15c43c2494f89921d646ee80c501860cf42c78087010a414488d830b021a4012479c9930aee261246cc025041d1e1620980c5017602240418027002a1e141e2845b11931aa424a4785818a02ec30684948d97365c2cc424b920e37743ac88d90f0a1b2c45a89730dc6020c0438025010a157c0a182b7062e1c8c8228f131fae092c39987cd061e0b4c107903c8d9734244a788f3056e1bbc37187230112021c2938e0d0e7e155c2b8893d12e61274365898b0456107c87546cb8112021c01e8643130e167c1cb86cb114f2054259488d8cca1d023c2c8d90f0a223446483170dc61c8c04480871a1222942ac917110ea21543278659115200f445348c9916a23242b085591299232618b8723132a254428f88c892a302240438e9f0c9e19644a9803d12a123260d688c9134320cc2ce4995810602140bb493f8cb637c2446c3170dc61c8c6f288991a12378c4748561111a20cc0418085119623be0d68176919715842ce47858eb2232c477814302b2030c05d80850f09232e46c88cb0aca24fc37188d9062e1c8c32c8e90927f159418b86e30e463a440448083010e191c32d864f1be2267c01e89530ada0edc22d48cb8aca236418b86e30e46) (q (ReplayFast.packedGroup 6 0x8fc00e80c723ee494402e805b0a8e107407a80610ff600840648db71002117c6eb805f0ee609ec4ad88710b2213240c5800d252a4a8460d833c9f2f1b8c8b84d418cbe35027c5c1a31c3124e62ac856312713e162ec85ff13493dfe39089829efb14c425f4f7b83e619646c04f79844636043cfc83b0f3d3dde17082129ee3076c1094a45948a1c1a7b7c6c909653d8e34d8dad0e191a3623b86390d193d4e23e92ce8cfb075c33e4f5194920c645cc4f4d872e171a793c50d0936137a6e9cf271ba640c279ac7010dfe0f8a799cc290ce630b2781c0e705653bee614839118b9152606e85489daf077410141698abe05a2732c5b3005d39361ba8cf69c3304048fb4df181f2486a6efc6610b6a10c431e4dd5855a19a41594cfd834a0cea53dc04b0145265628785150a3631fa478c0e70465232603b80750182006c1ef475b8cae1702180c6eb0b42241c38442958cae458a028c0bd002633f4051403580ba016c4ca854711e20fa401a80511be2395a028c3e9019202f424783e907da017402d8547019202f470c805d00b6151c6f8844f1fcd00d64ca88f1052a0fa4464803507da0c047998a7b087a0fa402e805b0a8e017c028873f0e7a377c22784491ff23c0c7ec901f1df601ec22f875b201129ee02e805b0a8e3752464c3e9019202f42478295132a017402d8f351c5600ec03d805f1cb2151c47883e9019202f4028801f087a3b5c3b287e3119212547a6873d089e11247308ddf1cca0db472a845f084e29ec30f8efb047e39327a6c05b00ba151c3574f4b8ae205fa79ac9951e67016c02e854707d2032405e84951da6123a788c5d31d5f0ae41644e1f8ada13124cace1f1e223abc4ca4e1f852a047c7888e1f13293cc62ad849d0965387e70f871907d2032405e8543092a12f43574e1f80b6387c3104f2b90ea156c24e8f2a9e5f1c6430e4d979b2e1672796c34f06753cae97b84b29e230a540908f109e4f05940ad8f1c9e230a54091805b10d2265414a83e9018e02f408f8e851e220732791c66b22d53c461ae80c9018e02f424788c922d6072277ec6d10dbe0bea4cac05b12f20d0c1f489949df7032405e93bc91e323c4030805b0ff60fa46f84e0d85320c6c1a64df18192031c05e88c90392123c24a85711c1923c64788df111e204ac14a4ed388aa1aba478c05b00c2017473182951d6e3b4c4784ed782ca034c0494ed380c2016c3fd83e9019202f47698e0506ba123c464916a9da7031c05e81c89d8b1c0417d4e878db61312478c11f1d010a5647882951d0e3abe1f480c9017a123c38c8ea38a86150474fc56d1d2b128426240d580f609ec06a87769c9b09ec726495b8aea0324063806100ba016c010801d0dae1b342a38dbf23ee141426b886b12b539361408ea49c0345b42b884c4929721ec386475b84f629ea14ac29506030fa406480bd091d0a5602d84d50eb60fa41c4830100ba0a5426b8e011c750a5602d84d506021d6c1f483891c02016c232805d1c763a5422384530326393471480c9017a125402d805f1c82014414a86b31ca6390c6e4927712953a5603d80811c5211347264de584560c323b0c7610e191d6e1f48de5019202f424a848f089e1d6a748c57712d91d6e030805d1ede016c72587fb1c1a1d6a743c3e900be3e7c02d8e45019202f410e93bd1f5d39ce36f86d30a093946376870691e3394418085751b3e0fa406480bd091e113c478806100b6393c7e483ed1f8939be0dc859c9ca30c042ba8d9f07d223c41f4805b10d2375270fc0c9004236fc918800c9a07340c24a4de5819202f42288de50921382633487409baf016c6eb87ac835706ac3bd4dd78192016c0108dbf131b01c4400496b8ab6387a3adc1251f290c06704830112d61d6c297898c8eb7016c72784d50eb53676383885910e525ae02d8e090602375c4b58e4f0eb70fa406480bd091e232424a805b00be390402e8e3b00c2392c02885430a8215b426484a11c1a131471f844708a606147268e290102117c06986b3052a390c7298d9d0eb637224b5c3010192031c030805d0a0e14a4288896b0b1a13f271ec5a30c96170a716c6db0d9e1402713c61d0c36169c2ea4e198d5e12526eac6af1ba938562d085c09c1b34747024e0987d2032405e8e091c1a1252707c56d1aa5383602f80611f4a1acc10e8fb29c130fa46eb83ed1c01381606380bd0399380606480bd091e1254359805f1c023e8c10e8fb09c03113c3574df59bea40b40b08f2a9beb05940ad8f189be3018402e8fe902423e526f6c4a10ada34326f2c0210026199c33283c28a7312e429c4de38ade13126efc0c7003a45ac0a84dd78192031c02d858d10e12b964da8e3f1c52057471e49b5936a38bc0b08e6c936b05940ad8e2c931308247fa489f8cb2227a4c3c2a706d125e602e805b15c9042608581090ea91d4e3a9809292d319b43a04961893612ca4afc6fb05fe2582495c29d0699249e10c821b1d610c064da8300923b396c0918e4291e323c44af852b124d23c628a851912550c064b4830312f20c0448e898700be439410e8d2522210c064bc891d1bae0c044c3805d00be3ffc10e8d25201d0c0602f805d1bae3ffc48e8969060223c4303860b1ba923c628a88f1041226226ebc979123a04a44c3c06100ba016c76c8e69099e3b4a48ec05d12f2018427e896900b6) (ReplayFast.packedGroup 6 0x301289fc8430f4a44fa949cfeb0b8d4a3e0368226a51b32cc2ad8c80a51702747a5434181120d02943c5610ab231d23fbc7f710814a1641e882ea50715c493a5281872a31026e6c5590a2a37348a2527f8242403257bcaf70c92193c3258af8a4fb32f45258caea4eb199c1e352738e3e078447952718f6e210a0e7c1cf0d3549be086806d026e167441bc783106d1e163c2869a9f9b03940bf48e991d23f32936c5a50de619cc66cc2090bb5137666c84dc9ff711fc7fd526b805a12aa934c41f0881315642087f707ed28ee51d8c54a4cf0e5c7988feb0b91498e1cb90d2a4af13fc28084790b194946065848ea49f0a4c89f524d894e45ca925c29d1ec5124e0658492a47f0a7454f5239883648be25383d5070d48ae2969208a43b08247ff4d378ab234dc2a75219863606fc849d0930e65485e23a8436a41f0a5c34c520d894e1b82905d15116a9482614b8f629fef106c7fb520385fe47a28fec81d0aa147e65e1831b158147d610082c8a3e747048f7c04b02f947b624f85772391217e14c8698908b211442f51d58e3e33ba8e7c1bf0699436e62390da9877127420f851d071e12cc220880910252b5e61d865b0c9a2b5a61dcc3b0c9e2b0a433c49d10cd47060bc817d01be029a8dec49d22b50f0600c802d078142ce38f90b2a37346e4326864f158d46e6626865b15dd46ce8dd84faa35714b46404dc1852e0952604cc0917ad30561498346981314a45db45178176031424a450b8a16370460491aa8a17145c60a850a8a2f31ac63f85171815305628685231829142e610850b194546ae63885111821468e37786eb16b518b62d286730c5946862a084bea33f066c0bc51958a3614bc60a5193818216228c6c1cd02f5402e8dd843720161412033c17900ce05f28c4d02908b5461637686ef168545ee442881d22b545c68d780c30b1945a68b4864d0c9e2b4a8b4cb070cb6318a582cb050c9e192458551678aee34dc8a24acd959a19343278649159d425e2959096a2cb07141b351578cca0f1a8a7c4a10a6612fa8a6c13b0aa942ce3908cba98bf1c848594b0599da19545834acd959a317c32d8b04946315942b18a30a28f0ddc21c4acd8ca619545664cd99036208257bccd90caa194457b4cd999b219645825141822a141252eca5d0cb22752898c49f0a9d44b62bb8b48a24b1bfc2d986e0a23f1b6c368911ea247448c2ac85631891448e629855d196528365068559141d447e10685fea2231b8c64d510d87121312885c3891b6544268b08706a20b1bbc14a51038dfa1b82877c64b0c9e2742516d0ef0ac6159451650ffa1fe2f242b58a0ea1ff158c2b28a08a1df312c2b58a50a1db43b4629856b14b543b62b18565146d43ae662856318b5439e02684c4a1b731d42ae8c409b67192c6d988f2a1ab196442a50d391e6229e4538840a06340c438350c188d610da6b1c657072e358a85ec51d072a12ca85dc83d0fb942de02683c4a16712746b150ab872e357a853c1f322c5311e2ad85670ac2311a850ca87021a2b8a820d0411081427e4228872a13316843759162a12f06fc6cb50938fc2203a6b1c6e71ac5423e40b8783027104ce08688170f0604ca841c6eb0e1141c602480aa870b0e0c1c250638a3e327a51dc64b1475315662a86590cae2b3262acaf70cb6315251dc64f0c9a2b22515c5d50c1e0f02514ca2b20c628a42b18a3aa0c715942b58c369457159c2b085691455417e02480a4a09f0a34138504b8c9a192c62550498c9a192c62c504381c60292820c815096d40fe0dc8ff8994f330c2848ca6a077127445f503983c2170a81bc07b00fa3c8478c860300fa01ec4d28dd10bb23c3281ac35923220d0a818c875103e4512817c6fd0bfd40b68a584c0a05311ac6db5025836a2842811c0cb0675125e24b8706a03f15b41dc84c4a0370c8c7c25015806a24ca805c0cb022909e63768278a01300a411f4a458196291269bc81f1a6d40163288fd69a0f147c683870ca00300a48fb4ffb890e03327fcd34b0e0d3fde09d878a9a0f15c443e88331a0d3fce24a80ed02f522fe38f85a50dd621b445f4feb902a210201dc477148900e601d8038948b08fc0168db68ff71bac52287fa9fcf1b6c36784fa9fb703b424a4fd988ee1a3a7ebc8551fab21d43864fd38b4219447014fcf909a3f3643086969f971be429a84fa9f8f03bc1594c098a2614a46044fbf89521b827ddc4a90222356a7dacd5f10e93ece2cd8fb1903a20aa385c1050e153eae15282769f4f125c3864fa58ce632327d1c5ff0c160f7a7cec3af0ba93e16682915083ff0eec0ff85d49eef065c0664f4d8372365a793c6510e65388614e8d6c9c2721d43834dd783c608fa6e0c51d0a3e142460b42798a26326a117c279045d24fe296893e838306340e0479983221e62312c1930c49364614193569b17192c7a64d898dda3c9a0b4c31902d1035602b80d49aff156c710414d831e053247ac64b11e90f4623383d09afb03bc6e04d498936384a60dc0ef26f5224e14188929123117c448488f832a223a444c059111107960f28f76930f068c6d1495b8e8e261a463c199022d171e32585c68ff71924463415381f2054a2c8c0df1a9101ae03e87250102362c8dd8d8900fe35fc9a68d7d00d6364436a86cd1f0903d60aa802b0e4a48d40658db703420032010c01f0e4a)))) (q (q (ReplayFast.packedGroup 6 0xe3e5f8838f16f1438e11b863e9a1b02fc9284c9b833e045a62fc293044d30ee15e92fa981f0c5454e42ad97360ab25bccb0d18d2325c62f8cbe89a7030415643418e8e014433283410ade1d0439284d3054e1ef41398ad783ee08fa269c7470cca15bc3a087250dae05fc0e281c300ee108426987ad051e003468690c0851f488c14782450ef5134e91d84d300190d063a380510cca30ec56b874103fa1c940bf81c30a860d0400888690f5a1084972824504721dea1a0c6cd0e4a1b5c46f82ab2476003443491bb0682142c23a84fa95af30ec0288665181e07140e18ad7054e07dc139823f121e443c80a80cc95af303c0e181c50ae2155c3a38ad716f20d8c8f4833c96f3180417e8c9b221e123a56bcc0f0a8630ec00881c30ae2155c1ac90e321662b5c16391e9057a489256bd2e5263e149c56b8b78a44b04548b6cebb1f7a048480b510f8d0e11ac6a04c0fa646443a56bc3170dc607bc14690e3181e2b5c115915e96f32de45c4510f98761d1c028820100ea443c8b68364a3eb01b4766516d82ee47a4975510f8a860bf40bb81531e55438e6de903b8cca16a4351863e9ee7438c76a821d221d30ee3a380510cca1ef461d87410e4a05fc0e2854300ee21a4210876925ca091c910877a9c230ddc0174c3b8cca01443de86010aae15c47b981c30a860b2416586df0da61b7415d82bd057207941a885d50ee2495c285902914564a3461d86e31c2140a61bb846b08653dce02887470ea219943de8f7305fa19942b885570f7a180464dd32319352de628f8b78993730ec3718c9a9ee715c433285a9145617541bb91c51ee610ca61dcc97187633527f6d2a50d2528ae33285a9268600640168a2a9ee7032c97d4f2b9fda3e6472781251ee51ef6153827680a33cac3a380510cca15bc3a086d70db213148fa82c9076e4dd2028cf2b0e8e010c332903b009207f402881c5038605d42a180a70e8221a48b687250d9a1b643de850b058e495c1a88771001a00ac814405183fa01243a3866500a21d04310854310d21d1c3328741025a1352028c747010615c402880a7017e030407092bf244a0d9a81dcf2b0cca0b2436e82bb0baa359c38e903b26ef1a846a0537583fa35a21c7c38f18d13fb69b98e6702563fb29b9c11f02423a1261dccef186231a461d8cbea0770a9c11f82709c23326c7088b0c993745a485991a30e0e21d497b876d20760c5c64d41ab8e4a48840d5476d97222e7c5be876d17094dc6016802923ee48b4065936f9b7e00329a3c38308653cae9a38f2b0ade1314263936b894215029b4d24d11ed4d9618d8252a49b4d149264c15863630529afcebb220208748665193817e464a977c47907c13cae99192ef0ae2010c795535d97660c8c5b052efa6ba01249778d68a6bb19949a3935b919a17529abc6e31fad23de15c88f69e571abc2a1886897e32fc479552efa5de1b746ae52ef8cca4d1c9774c5f8636196c62f531da63a3f02708cb61176633bc6348e11197d4d5618b831b16ed4d4e9a082c6a69f1bfc99d86e0a697196c12e495d86ea257298cc1bf101d4a363329343047925c698c8e8f12e242428cac52d2329094e149825296f314a45bc5287a50e4a329a4c2f901fa1b829a3d3370e394d163808fbea0772a745868b0715ba2ba45818a87056e1b8c81d5343846e190a9a0c2bb057a00ba99ec3ab26594cee15f933a8e3b012c38e532781960f8245fc6e3117d4b96972931ea6334c9c98c533b858200ba99cc46f091d4cde0fe9320a6671af42595331837e4cbe2b1859c828b0514033532d91c20b2415d802ea657314c20f8cb29877193461d5327843e086474b4f8586460c547c24e91931e3a444c053258e0212a416086e0a05b15bc8165323a5c24c7a762cf530b1a161c0d38ec4a6430b2c16482b9060930260fe8276871f30c41c78c9697e32f0c5e9838f17c12f7e6048bc117be14745f84c099812148c28f8bbaa63f30c464b851d19a93cae6008bf917c22fa479591d2a63b40740908ec6a63342fc4b88eaa8e071c0c370531582ea1d026adc1131ab54c3e18a8312a5ff0b0417a440b8ae2102a97dd1f702ed4be60e68176a5eb2d7c1918bb0a5e703ec28041c183ae0702978c6531d9d4bbe0fe85d4a5d3025c152827297734ba42928bb8a5d32f5428c8bb69773143c5dc52e58a4e14bc55b4c0f8a4e14bc60752e18a5e149c60951fd893a156c8fe52dfa5be14942878c18a5bf304c28c8c72a5bb140468d84faa5b72ee40868b1c918300d446052d7817e0cea968c37507c54b368d18706a593043480b50058dca4012949d2931e614b1e22b8f4a9b1707cc6c551fda3fa2212938d27104b94b1618282c4a58732ec2ad8c90a29320ec4309148a5830e4444f4c9f8a36327a13cc6e304f1402e90b900aa57f1d1c8e68368a2f71c7c2ae917a9ccb1bf437085b18b62399295ec6ef214d4aee1d384c4a57312846a984c50a624ade02683c3253f00b410150a78b46192c853494b9296170a2e3c64b253d154e2e3841f107220742a952b18a62354a26ec49f09b94ab60268baaa5471ec43ed4feb9fd63cc24a5c83f1295242e2d1890a9bf307cc6fc870ca53f1c1c6fcd1611bf14a7641d930b1bf1137637a810d09b94a6e18282c689bb15dc26e52998a6e307294bd165019915461cb929689bb13742a85297872a) (q (ReplayFast.packedGroup 6 0xb0c15d82bd070e013c0174a3984220bea510d4051472149451054058a32143c50f5403967e2e441918be0a8032e645a4832317c927c65e1831d062a27c29ffc72316f94ff618d831d13893e1e07380769f0719348bd4f4d837205a2497c8c30c9e24ba752c4a1220501be044808700dd25ce33589729d1b127471ac105096937be8a886f1061924360448083010e02140478f451e1e107c0a1890c9ba7374c7c349738ada0edc99e493d87623df249dc973127a156449d49738aba158c4b944238106021c21148dd9bde2372719c6630e1d38c6337916a8c8b02240438644932f1944324899701c226a23aac1211f7104fe0618338827b04f409f87549beb19ac28b83af2679091e6fa8f82848738cc1238e31048638d2123c245048e3a32745c5651e9938ce7198e8b049e3a92743c669078d352e2b683b71d0e352a9fdc71f0c9a15ac42a5109a21223ca9fcca3f0ac229625f3ca4f0aca32ca506ca0d0aca157c5f340e1810e022401e40a584ea038405253f78e3e192488853f5863e159442a53f3872e23ca9f8c6510d3145868b085c49b6b19446da53858d66187294bd385252d124622580e308d61242914d2290b814fbe07184530ecd49ce3259272a7db1bbc6824c798a5a31e21cec04107394fae37f82faa7d340bc1eb861ca7cf198c2d7863ea75715b49d54cd98de633629f2c6730d2d413e18a8323061a0d1c114904ea7c70a749f0c32327bf1c8c18a9174a5e74bcc96e534983e638f2272c4e512110be617a82f9034a4d2447c811684ab0c5c12a4d5f9abe384a177c6e10bfe079c17753dd8ce21a5a65bc019196d0bbe177820ea7b70b8c4a053d985760b129ebc56d076e12fa972d2e5005d1e163c285c8a71f08249c753d58316060c72b47e78dda15dc8e3439f86de109c3f3839ea7a701246b453cda6de0ddc0064e23893e388a815c6ef0e113d3e2d78f4ea04f40ac81393cc9efb12847be538b8d0a0d129bcc08726f140ae0b293cc9f331bcc104938a87cb11b41f24f298ada131a0b0c6e70ad221520adcf9902c2056c7944f999e2e05948154f839f063bc27c3cef51f0e05747cc53cf9f0205747c94f839f2a05747c153cd9e4a056c789502782c2409a689cd130262049480b4e5b9cb604c4092900c9cb7396c0938eb0a797085410882eb03cd4f2601383c28aa715742a94e4d83d208da1bdc37b07850fe61fc8e4c964b1bbc3768b24a78b005c9e2430f856e0c3a928c1a702353e6e7cd92511c854f1e03f807d1e1d4f1601583c2a787047c775423381d208ca529ca53037e284a9b1c0e526c54f060d3917c83c7078c10753bf80ce4ef60cc8178993703e464d53bb88e60df41f353b9a7722fcc0da8a1aa77306fc0d98a5a8a8b15143484a8f881a2a3a9dbc4690b2d3dd632f8f74a76b11a434153b380aa015c16e53b18cd209c29d7c1a5023535862bb8d60896f15a408284b6a11f423c25b4af38dbe1b4c27f4adb95b6148457953ad8a5a149c56a53ab8e4a19846bd468788d61a1c31e53a985fa47a29d3c55f27470c6442a53a185fa34aa9cfc2a70f8f1d1c1b3478d856e159418c87c706461e34955830ea3671b8c2b5831d1fad3f3e7e7862aa35346a48d9539d809a1db26bac44b1ae9336e18c8d9698c3336c32b8c60a3ff065c04280ed23fd4e6e0f38212850b03a402d81a905090d5e1ab87408fa7064c3e9439d86da0fac258839c9fdf18e43474f9b825604947b44f758b5218fa474c65111d1262e02e898b1fde3e6c0928f749fdf04840958fee91b3194c46c53998ac6215288ed11d0bb244529cbc41b0c794e562b18596a727050c525538f856e0b620f0c1e10eb54e3674b85d91d6d37866f08706a7170adc19182d8a71321d497b89608213042416e4dcf8ab2373a6c8c18d1b213d3e32e8f4e8817028420541ff8cde07fa01dc639007523ce32588f29a9719ac6a54d7d87fa35f29c3d1bb0019042602a81088657061c1954cf984be33e28f1c04523c5435637290d49bb31b946ec5385854a03329c1c55d10dd4e0614e9174a6fb0af4163537981da4b529bac1ef0b91341668287088f23157c24e8105096a1e440b4535d837215942cc4fab847e09d204bc0971f554d4e0258176a68b032c34753438c7e247c2ff4b79810a020c5bc533d8106022422d531f8222140497784fea5f3044417c52e5a6764d1295fc085010602ec06192f8a51b1b443698102a4a304ac08f8e5a8bf317e4370523b88d6123a1a0c3bd2679014602881fd06824c8213cc56304f14896342823ea447065c8fb520da6ba30028c6c19b02ed443e862821b1d6543a6380920ca1c708049a9509b85723632687c52d186d0bb617686e084ab08ac12a4adf95be39ec6878e44851f1eb41478420a0530f2c65850018ab2459a1c7c7210e462e7a028c341071e01440be8d6f02fd3efe1d584a309893d3e342863e9e8f1bf47df4f37a00208da708c1ad02fd2de605d80c3231928ae43486ae8edb022470847698e4a1aba332c66521d23d3c12390a28ccb1994121824f1e8d199679b8245213506ae0d58768871f15bc9918665068215c42b785570c020e3a332c6010682155c2b785710cca42cc371870d10ea4bdc3b646658ae215bc33285a9145607e45bc4a2b8b52199451590290ba92fc602380748edb2fc48b4876d062a3f5a5bcc6a121c5) (ReplayFast.packedGroup 6 0x52c77285d90416506c00781d31dd20f3c77183e900da237c714428b83823bc4233814b1dca17640588edd031601f414480f1003a008c0cf82cd019e497c26b941b05163bda067c1c11de202c476e80f1003a008c0cf80cf019a11bc2358ef70c4a3bca0a5c5ed0052052ca0e820e829702c409d928d0052052c3408ee9041e34a469282c105ee38a41ac80d71dc1052e2f4818d03823bc477c846701623b740c5807d051203c400e8023033e497c26b8ef702960a2e1678ee8829702c476e85d71dda17a477c818d00aa0704778846703160a2403e9301104e051c773814b1bad051e0588edd00fa062c078828900aa4c0416b9351248e051c1858a4d02b20cac19f81cb1dc10536236814c838311b400b83fd038201d471441c183823ba401583fd07c208742f78ee48383008c0cf874e831b00a4909414d87fa0f820a5c61f0d0502c60588eed05163b94a0d8ee900c63baa0a4c45d005211ec23e84771de23bdc779854b06e217e2058c28b1dca015c07c8edf00fa0a240788029031a02c40db832d24ba070422e847b08fa11dc3bb8ef11dee3bcc0a5854b029a0dc418581490855070605880fd01f634842f2802b01620f9c0db80f91dbe0a2c77280fb01fa008c00e819f019a10d43498057033e348430f84f10dc218dc0e043e7816206dc07c8edf00fa0a240c6828b1dca015c01580fb01fa008c00e819f019a10d43bb814b065a497407880291a423bdc2318ef30a9605341858ee7047e18dc30f86e108560dc477884f907cd118e76f8db700ae187c31c81c183823b9a21acd21086a3bdc23284611de23bcc1f38635281910d60cf8d2108c63bc421a845f1de510d63488489086a1b84278c4f70b1d118e27a83e6865b00ac07d80fd016203e476f818d00fa0a241458ee500ae06dc3bc8023003a067c22e80cd065a3bdc16780e91dd20f4610e8e28865b34842328ef1065a0ff44a941b7803a008c0cf80cf25a902c607c8edf031a0a2c772828901e200740118029033e3be41e880cf019a11b4237846b1de23bdc77985d90a9602c442b87ff276a22440a4c61f047e3b9a058c46f1dee11ac779854b0162497441281490b0605640db91b71dc10f4677c80f91dbe06341458ee500ae01f4144928908c61de493d882524ee13c4264888f1de2382c1e88eef07d22fc40368e28911f132407c8edf00560074011819f09ea3bdc447854b1de6350c7fd850289e303e476f807d051206341458ee500ae118c98088270f3a00ac2788ef71a46176488f8ef09a470a2c77282890052067c9da861f047e3b9c33e82cd023513c6231802b1a463bc4928828b1dca176402b80f91dbe01f4144818d26021e74166867d04163b9c0e9941b1dc636f4774446381f603e4234846708c63bdc7788ef309e24eea944c19f25121bf437f811aa5133be407c8edf031a0a2c772805701fa03ec00b80291a421b842d785a7047e3b9c0eb830b2512224c12082031dc607cc5d4528980fa0a24944935108ce118c77891bb1de50a2ea0f828a8bfb17d42fe86e08bf350bc21545ed80520842145c029041d0a261448029041e0a242fc8ef9051617b22fcc289005217a410845f38be617e2144c01d1dca0a061448ef9033e11c4140463588ee18d46db5361822e3b7288fc3fd19ed36a615f911f224936460988ee09a4f509c77042ed858203f417649f7833e3cb2313d41b1dd1138e0748076833f067c2718e2883cf032c05f8494833f032c05f819f03ce3be420986268ebb1a9c24a475783d208fa340c0db01b23b84a128e288bdb507477644e58cc61a3a271c0bf1a4d067e0cf81e79dea36a409881991dc1067e0cf86811dc1067e69081251dba3bac0cf8ee505d208544fb820f0bda138c0f3419f819613940928edd1dd61c643ae8ef101ae060402981a51dda0a2c0cf8edf00fa49ec93b87571b2213242a083e9081a50841e74d9180da0f423aec40109da15023abc5d70bb21d74778468189ca014c0cc8197033a066c76e8edf1dee3bb46c88eeb1dca50d434080d926c23ba2340c28b00fa0604065877702821f5c26484d70d023bc42eb875689cb11a42728ef7034e36a2272c46708d2118c7788ef71de60fec2724d91824a3b840838da900aa01a40cd8eed0516067477b8469032e3b7c03e81810ef21ddc9bf87d7286a1a042eb82151ba20b346c88ee6a86b032c05f86952867104c24a543180123b9c1e985d71ba1484e166820e87cf11ec1f349f7841e00a408c400b83220154169800724f6497c965800b0415001e002800713ed1ebe10592130f5d50be30f823ea42301fc141927a850309ec1408ee924223b9a6c7c2311b1d50b677582e91db950ae23e868ea8530304348428588ca0a1477b5427a30e3baaa12c0e51a4d508e1ac8eeaa8430db4777541f85d23baaa0ec2e31dd5506e10c821d1dc6494c7145419888e451a142c45f1de602241424e0b8bb20db423383d28bcb179470550278cb2409aa0bca61190e2ea43c88cb4a04f195c5694c778a4e14b463b48aba04e22aaa0acbf9175a0c8c5ad44eb96b22fdc1918ba889c313ac27086e0a8272acc54383231539504683e8e7b02523f8aa07d15116b117762d085dc9ecb04a409781311ec92b6e9d68adaa81b13e4370540b8e0213faa04c5ff0c3120d623488349d170c74745540781c6115499c54058dba))) (q (ReplayFast.packedGroup 6 0x42cc2b68557146e29a4527864d083e034c53085a304a2289c1c886ac84a315b451b8a4f083e296c2ab85070a621d3a069c77f14da15b451b8a4f083e296c0698a270a6209263168a4881a71dfc53686e30ada28dc527841f0c9a22bc4598a5b097a155c39f850722ce10ac2bd857900da1c347eb887510f621f4402884d0f461fd4419844108860fd42ce838b0726034c0df824914ca0f4c2d387eb0baa4a44128809084931fec2d2862b0c5e19ec2ec824924b208923bfc56d146e293c20f8a5b0aae141c299874fa2ce2922358c3910b461ab647288ee84a315b451b8a4f083e155c1f481ef149e296c1288a6d0a6617b42c38a4900da15dc38c8ebc84a3296c28386e322a63f5c43a887b100a1e8c2218251251d1a4e39f834126b51a069a0936f0dc118d601682368c5b144c37690308c4f147c88846258c4a189c73c821b20b5189e10f82191ced189682b8e75043a41522fcc029002e080a2f6c04500e9179693885c28b071c8c18c91108a7315b493a44f9864606cc9f644f78e4a35da27ac3970eb513c6360916289b316bc00c8497841e17fa237c1b31251118e0f986590526170c4a588430fc21e944078131044d10d61bb8db68857156469b85970d7a125a1dcc9950772149c2968c6a87cf11ac225843687a3149c63c43cf8e760d8a1dcc995194626542908c7086ab15dc657432d998a1944669432ba2da0cac7b5812f1cb90cae09481231c890c2e153836285ef19746a0837b0c790bce689941085c312849eb42d7857a3572169c6490c590b3e1d68f28851719b42ea42898ce23dd2142c50d03810a0e36986d11bc60b24140c38926e9098e2b791a08417150426041d58ade13042038de283a71e9c0bb41c189360e5c2b384b2836f0c6c86a419f83f60b220c9d3f90ad2159463f41918ade02741dc845a831b1c8437391fc829b1cf40bf414b834246320a4c44b1ad2006c21c41418d161a4423b8642803b19841a2400f8012375a003c0071dba003c9698e2901da04947704007801e03bc774801d000e067ca0f811481630dd41ef400f801e02c400e40ffa406186206bc2c31b1d02c602f800f0d024b4c7148053033e34849138ef30102035c778845f06e2087c0588ee31dd63be44329241240a0ba417082eb04fe175c2f18eed1dba1b840c8927b24ee0f3c1e983e907de0fb42648ef51dde1c6429c40d780be067c23680cd004e17bc0a6400f9dd21acc26c80d70d664ca424a92d31c52104c0078ef481af3bc40a08d25029203fc77292d31c52508c77080d708ba03240628053000e067c05882cf08d60a0477c8ef71de60624040927b24ee372444484c926c103fe9bd82a70e7e052c07f8d268297078c902827481ff4b4c07f8e28828334840a082b109a61aac0a5414188ba4b4c7148053000e067c120818d0d563754131826b1dce3b8c03f81d51dd6461c1a78ee102fe3bb406b818705064c049b688930281063669087410d620acc0a5cd351dd5003e098800e8293052477285d7033e02c477c85d91de211b43a783fd004e0f820a4c5d710ca374410a86b31a4a0ac413a866d0c2e185420991e4828f1fe43dc414182a23b7a07fc125285903c62d485d4816303c40748e2901623ba423886a11b4a17a434840f181623ba4238819f003a17a448b40cf81da1a84238943281631a8423880ef092a34a471484131dea3bac9ac8d9080ab11c4348400fa8463b82004c66304ed001e0e08ef1001e3b7c003846508be3bdc4c38ef2800f001c0048ef6803b506c772400981623b7400e8023033e1ab42378ee1019a03a40928e28800f00a40038ee52426001c772805501623b740c981c11de2135c0078edf020203fc14480f1005234843e9877f0fe2033c92f807f010200247738ef307a6175c6eb82130c760bcc37040cf8052033a02ac0071dca00a40a08055019f033c2eb821080ab3bb402a81c11de203c40588edd02821f4c3bf87f1000e3b940c984d7001e3b7c07f82890052497c00483d30bae084c6ac896e80ab070477880f101623b740a087d30efe1fc493280071dca064c26b80550512051c92f92112861051e0078edf020234849e585d7019d0506003818d1dc9001e0588edd000e0b4c0a38eec800f070477881411df217640588edd0326135c14480f1019e001c92f4147a8363ba40cf82cd03a50506a0d8ee901623b740c981c11de2135c14480f1033e06dc0a0925f028e0b341698ee11dda0d5419a4141805201fc0408ee702823bca0a3d41b1dd206dc0588edd0326070477884d7051203c492f93c3059a0b4c4fb8eec828318e411f400f82823bb40078ee902963b940e08ef1028e0504776819f02920b3419e414980fa052c77280b11dba062c0078ee90d02086477181c11de20a24078925f099e087477a91bf1c5105060078ee902963b940588edd05a60502007c01d0046067c5c9800f08e23be20a3c28507a10506340800f1df2052c77280b11dba062c03e81c11de20154144801d0046067c10593510282051c71284c909ae3b9c77b814923260332105c01d0046067c22e80cd01d20f42007c1c11de2052c77285d901623b740cf828b001e1a040678ee905a63bb40e9cf2d1dd5003e0a58ee50c4e02c476e814b1dca003c77582d31dda0a2c4fb400f83823bc423380b11dba062c144807d00aa1ddc3f893010f3a) (q (ReplayFast.packedGroup 6 0x3fa632988849faf16844774fb9875e186a3dcc7b906913ed60da85210f213456372865109b520461918d151f310636372927282bf12740a18723031a20442ca815e8fb30c8c3ec8eea9f670dd49774fb18a3e25aa7d1d33b005e16dc47c4d238cae348a7b6c01527913b168549101043243323b0c7611d893dae23b84329e5b391c0948f6c9c77049c71d4ef98ca6194462d4ef78222040a77ac503268e1402687cd0f14353bce2f0858a88770c8c21d4ef1820616c2777c5630ad6295a776ccf1053a3002775c323061d343e19189ec99a3149c6874c9399a214846494ee999da192c6704ee79f7241d408f90109dcb18ec3704919806a2462771ca07037e288a16fc2df066d3b863778b489dbf15b46804edd8dea2d8264ec6ed1939217e32a885e9343195c4d04e8d8ab63a32069c56f01a53b162b090bc9d170c0c95f42558c9e0952711c55d1c453a0e37585dc9ceb06740e646878cba1a1a3e7c5650f9d1d76077875c9ca306649544e298ada4aea147d245051d389615393b09aeb11ac6ba4e1d88ee3fba70bc5311aad1ef633487bc9baf19749c54dd580f64f1a6e7c2b92499373602d91e29b9311f47624dc18c96498a6d7c65b2411369e32590d29b4b1bdc7d14d918cae499a6bbc655241135a632a922a845f119c1174d6182464dca688c5631a210afe15f91249abf0dd41bf84c49a6f18f423d80cc81bf037c3b34d3580960ddc22683c29a53068470e47f78e8a1fda693c563072e147c6af4d238dc621bc888883d0d7623ba690cfb50e19344e334821699b31bcc9c74cafa622394263cc56f1ef93156477839118a931ae1048224981b1bb428f8561238d241e88887070d82241a5c9cf7b2176203a526c6530d2d21b615a886c93ef0adc70b49ef9b5e1c224d0c5672155264e1ca91f4922f0f5c37e84a109f5237e0828de09127168466c4891863e1954437488f8a364b22444c31d27010c2e3a3830a90c719546e04857997a050c535484799d633c43398cee8ebb11c43ae48318dfa140212ec31f011e15ac8ae825c905f1b943738c0c90434d1c370481b8b5e16cc11f48078c1e0142401c6910c791ffe2d391028ff7481c15847f985fe34aa3fbc303058a1b4c38d47f38dbe128c252917305911fae0a1830e8fa7168427a47c785724da23dcd1db05b1073e0dc81ce81e3197c07847a78e460adc436479d90c6211c66c47938e8a0c0c4a7477f8a2639420e0c50903811d3e6188c230a263062358d1cd0f8d1ab615c86e08cf71d1c27b462b8bd208522e0c5c113860c544e045c186360c5c4f74475863e0c6454d443588ea10d22cdcd5107bd136e39193a2883f0c8c5e143f787fa2c5a169c04902f909e611582d282d321bc36085c082cf195c3268cdc82c7342c0fe828a82bf0c643c9816881a715b40af816302ce09e4069841f197e14cc64e40d38ada057c0b380d307ee32c4298838b218233540da8c3100da08cc74143f782c615b40af816704f2193406985370a66480c28383f706060b1c16582bd023246fc1c58ade87ef32940da90b303962f9474590c11b4d09e663485331889059e0af80d30ada141c0b38c4918d2314c24f8577036a480c59991c9103620bc6b0416782c6057c069816704f2107c26d83f719a9136e29b8c2307ef15dc0da8dcc84f34a6465f416782c61324069856d0aae141c1f481670a8209e46598cb9036a0f2c9018b4b021a34341f2811b07163fa21fac2bd02310e2e8db8b1284f3107c24f82790aee332c1c5855502862e9a1c5c3cb10421fcc03683f484f3127c7118821103e206c41684db23d6332a0b3c16301a615b42ab83e90c9a132428385410c06059c99586b11989059e0da8167196a168c1c8806d07ee1fdc3ad4167883e15dc7d9914482c7057c0698507199e32ec6778533195a06d42bb859b105a207c5258143175d057e06990b30ada155c371815f199e26ac6318cbb135e06d40b1882d175e4e9c32b916902ce33720b1c5070b39057e37180d3216615b42ab850702be09e4315870d2606058c62d864b071518ae28387070ada42cc13c8c490dc621d4981816318b6192c9d38b8482c715b44a489452166155c0b1886f02ce45a213cc41f0c9a15b499586e30aae141c3158b4b27522fa418e909704f219ea315c5570ada4cac0da842b9f2e268443e415f8ada034c0af842b0c9a42cc2ab85070c56308c2988ca50dda444418c8ba68c57034c0af90b30ada10ac32685570a0e06d431586ad0a623d443718d968d5b141c32686ad0dde2cac9d491b317851ab62ab858316f919ee60e8531193918ae0da864d0aae1bb46e78583173d10ae6248c53180e14c462281b51b9d057e859856d02be25144a4842b0c9645a40b38c5a885715b42ab8507071644441c9c31917090e2e28386ef16664d5c18e8251a7522f4a0b1c56d1292251418f816715a5057e37190b30aae141c326816302be094465a838b036a365a1c5c981130a0c7c0b38ae882c719340b142518c9a1ac20b1c993131e155c0b1844108860e440478cc515ea059e0fe869282c71b8c40388092606222c18e8bf32752482a0afd0b30aae141c32686e302be110c0b186bd0e0e444443e81671341058e32681631b2e05748bd416382ce058c2ce8fb122b5057e32686e3100e200c4049303103a20c444587070b3a057c35e915a81a7) (ReplayFast.packedGroup 6 0x354e00992969a4f004c9a74d0b8026342a657c0132809303600993788edb004c3b64b158026373a547c01321c51f1e00987c69373004c81649b180264d021a0c013068126ae009932c9347004c99d499b80263fea452c01311491dbe009876e931f004c58a498b802645ca4c4c01322ed033600980cc805f004c01749818026452a4bec1b9125525e618e81b3069925b62bb8cae92c74ff4503831f153d257e48485fe92af07bc71e49558ad21584511494f85ca4eba4a2c0130142361420591ff02f9229e3378d7a8eb7159c1cb8d270d761af4453875a9267268470948cf8a4e233a498c41b1bad2486050840b02fa106c8a649038cb2192c55e48ff8b5e4d0a12ac2551c7923b63d385bd1e6123ae33780a104e9239e3778ece84ab095442148d5805249aa467c9a11fa9230618b886e91630c547e9484b8156212c02480f0914714b4611489786ee0f0a374c6e10663004c198449f93422182144c397176d0736114828880bf488c0bf405d8472350476b405b8026028477582a90ae236140be84811eed00d66d68a4c802707340098303006a24cc009895f093e07340098745129e23ac305896300be016c6b2805d1d2e16260908f9e893f4054498810d0026182c4d1805d80be01744c4442b8e8a0d2e38d86d3058d032635c86c31bc1031e89090cd0bb244aa05ec65722f5004e80a80c70856263c490877f10fa20cc28984c90026032405e853d11da017408690170696230205ec557131e15bc05e88a281931dfc43e883310e620642898577093e47ac8e48c0d112e15bc47340c788561324490898f039a0324063805f00ba016c47f810d12fa16242bb8e6920323ffc10e900f06b2262a215c9b91242004c4c7896d12061bbc7cb887525ee10ac2ba8d9f12aa14c44ab89810a5a3a3445882c90ae207bc4a28d911336357430788d51ad226c2215c52d0aae471a05ec1b50b39004e009842b018e02f4374801300ba016c206832a8dd345b40e4841300ba016c17944e5a39a0b22009c4130025018616486df1bc5004e215801300430b2436f84c0803f42d476c821b21c9004e009860f12f1004e21589ab1efa031c06484c50b12073401080130ba21d041ae86e880271b6c368806100be004c00f82030c2a17fc46781cd004203241ae84e4919f031c06488ce935710ac4c780c9018e018402f805d00b6004c00f83b1081a080c4bc8d53098218542c486d10db617fc4d581ad1e5616544c549ab818e03242c481cd13560d7474891a1211926ae01080c909cb13943a04979839a1d1c0108013003e3824101495580c20174739442b92ae10ac498c1cd2752240a215c98f0ac226e42968931035a10aa085c10b032a379a498c41312610d4e1a987408653199c68e4207856e081c19482d89263263c806852d0a422552490d3a903992466293810520610d2e0e6805d00b60d2a460c05d00b63684733434b86b23caa159c1051ecd07364bc81cd0e3226e44bc81cd0e320acc89283210a0e00d4490870d10fe1f84460834b1266248414e82b30c1226c2460c92112f2073438c82b3224a0c84283870d10fe1f8460a8013003e2464460860504064c8248cc1cd1232104c4bc81cd0e320c1415c8d5d0c39246615986091231233e2c486e99d22262a159c979039a1c6415984130c310ace1598979039a1c6428380351242183c498870d10fe1f8437488c11232203a374c979039a1c6499b42b3934625e40e687190c2a2a3c05e82b30a0e248402e805b13620a748f291f503de17442e68f9b0dd20d2c3ed87dd0fbe1ec4981875f23a6233c42d885f045219c431f89aa8dd324844bc81cd151e1c6430a89b1053a017405e82b300b647d47cd81ef23ca0c1415c80c900be0c8417d869113563dd411486e9119e3834951885a8dd307343748921053a141c7fc831b11a947d64bc81cd151e1c6430a89b101e226ae490829d12f2073438c89aaa3cb248414e8979039a1c640fe80f1135726e48c389aa9f6f49fc7db4f69825e04a47b441cd9242031c05e898f039a06fc8d080c7017a0734806c05d00b63caa6d0c05f00ba368480651e39cf23f840949072a3b719cc42f51cd8dbe13128d9c66d042d06be0d78058a343017402d8f652327395c0918e3ea31b198c3a051878dd6192433989eea2f71c849c14eeb814219bc13b4d278cae349a0f0c6570b420782702c3151dd525e67028978a2db45646f151678dee1c6a8aec64b2539456e2af84da873f0e7c3c5512580be017418282b927d5440e10f8ea09fa71b947e950e9862e0c644ec4095809a0252726ce4d0c852776537831f13b9434e240858c908b49b44228698a17b15bc26350bb86464e3c3b19082801f003c1374f77810a3dda3dbc1f304ab1edc12a4f1b80f6020478d4b0985260a745844ee18dda3b82855c70507710db68a584c480b30db402c509ba1d24b9202cc05908ce49e2809c4cb2025057e18c815e9de30e0c84d4eef8db63bc222cc4590ecd39b63918bb29cab4f5473681851ca9313e33185b7046a18fa3aac7551d6528ce7778a330aca313a687cd0f140942a62bb8c18951b0c7c5465097992e148466a505ba45a05da82bd1e9066d41560778494a08313248ca851518413d0e03f807b1e85179618d8659052607cc2f250318ace0e5c82084f49fdf3fbc62c865b15f53fbe32c865715a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8a5b5ca0f06322daa5b8cd0906812ab65c18aad062e2dc25c1c31b062a2a5a504cb8314120c7c5504b8386360c744e34b65979a0c545c149f393e62d9418c8a08942b4da45b8831914294dae18a8b90a6d30c7418a89fe93e70c7418a89f2a6871bf436e934313614d865348b5d17f613e45d74fd98dba1b4c36f83871fb217fa9acc09b009d4cee8599356991f1bf41eb84a10a624b7259dc34d26760d1a140c28122d912be37185a31b6612bc42c4ad997ba2cec6478ad924e62e3a9a7cd09268b018497982c8a6870f6c2ff510d83de44342e45341940a157c5cf533b8366343a5f3cbe70ab2157c52d4435801a46ec21a85048de31bc4189532d8abe3b3a94ec6df1c52484a59bcb370ac22d3293cc8e71699129e01583db094d484e80f89b094ab32440b08a6891bf1c8c35c86c30e3e27fc46f8b8c946328c452a856b189948467708ece9bcb2ec418b8b0a92430e2449049fb9bca27ec18f8a929bcb0c5c18c89d096db37944fd831d16d945069a2942b228128069088a01062e275a908c319063e2a626f2c3150632284264fc52d193d31f66488b9117c2379456e4b45875a177a533c0611bc6080494e49178a62245a4f5c9eb14ce275c50b8de51401295e28d8b44947b295c51e856518f9295e2b0856914ad26e637686ef1689101e2b785df07660e8c4d581f5080e26e25b7c5311aa92a565b7831b062a2a52666d27924212d1e3758b4693fb484c6668a1093a727f44e98319152927f618f831713f94cae532816119194ca699489d30636284a994c31d063e2aaa59ccb4f0a3e2ce298fc31f15394b9e016801b25cd4c468b682c725e70ecc1d189b0a5cb2f4c96ac32317092cd662d8567190d2cc696a8b310ace2cd296ac5630ac22cb2253c4a725b9303e36f92f2965f2d5428f8b3e961f4d546078ab2834b06a40d284fc94e3070c1b34a6f94e20c6c18a8a6e94e32c3c18b8a7093bf2cbc4ef50ef863e0c5c5024b5793620b1a541cb5714fe192c5414b578c9e19645ab4a5da1de2972964c2bb0591277e4ef856313c929565188a54a57f0e5c5e952bb8372203a5a3c6ed0dde2d1a915d22b04e14a760fc8980a5330ef41d5802ea52f15bc7df8021098212944c54c258aca289a55dd3ff1846289c9fa8ac09207240c55d864f1849215e42b8bb0a51f038c139528d81c6417a944c28f06cd2cbe2b5855f165d333618f8aa896e72dcc18a831b15312dce557831716e530ae9a2833c974b33345f78b5115e249cc5d24abfa51230ac3278abea513192432a8abca4ff15a42b08a5aa4f30c5418d8a92a4ef0cdc2759118a4e708ac6f7524d8a82130a580c5cf24992bfe57f8b00a4e303040514aff8c92195457f4ce58a4e14b463e4c098cda3022580cce50c9e2c02935d1d30019499e28f850d188549960d49256a4c71c8c5c8525f8e024c7a92ec1b314a5493625c86e0a457417c13952279d763ef4095907ca44715dc66550638a36418c636521386360c744e8521195520c5c5b64b6f95560c5c5b751738aca1672544c657273117062e0917306320c7c544520b805a006c10151ff96060c5c5d651fd89421412199c33305fa0c2a8fac1c502f13f4e0cf8fd2a3d71b8439c84c0a3cb130c06984c4a3a7263414751c99302349a8d0c31d27f545ee241917aa33f059c62d517b891603328bbc56f0db613028b9c31d0b8117d636d85f50a09453628d852d1949452e236859a92db15644b651258e464492650c52d0a3632826e2c7251b89097632d825ca27f15bc95851218e3e337250fc31d02c127c62538dac92ab25544f88a1ea213026c1e148df8a4e237a4a2c5711289426e4518c309817066c19e49f192aa159460548a396561bbc30e89f111464ffc5be8c27144e426c8848c230aca3b3c3a386570c96301c616856d09ed44265138c270dde1b8c609856926461c1c2c1887525ee3074476c49d11d916f62de87a693e3228c59589f116fa289c5e18c2303721f640a18c1c9147448430e913f11461d1c2b784f70dc62df46138b2b185a1bbc2d1870710ea1e9c24c856f098a0e24884513f8c3a448459586ef27fe2df46138c132646308c2b0870710ea449456082a70e8e1d6c6038e31225702849225125862e4352890cb2b16fa2f0c611852d20370c540df901aa1cb02842b8817aa1c7399426050b58e9245aa7d1cfa301423fe284dcb7d0632289a490c5711241107e8468b1d211a107c5b1508d96fa0c8c595495f92be0d12816d13f1ef540662968582a02f15947675015809a26024b6c51312d9403e1158bbe89bb050c26e500d894236b27ffc9810981287650e856b0aca301250eca230ac628722efc4c509ca129425181fb03ea00ba17cc5e90bbe0be27fdc19902353fe62b784c1094a017e02f817c9f4715bc26084c7094a128c1e18fa30096017a7eac4c526d642f27e9c1f513013e8e8f783c28fcf15643f340679d22019a7bbc1a50a093bbe64d93be9db3054c9df4e918342467a732c6df2535384e0f98f7b052644fa1b6c1b31725004e009836c9c1b004c7bb4de180263bba6e7c013213537160098fa29a6f004c69b47f380261fca694c0131a51058e00981628b63004c2d84dad80263992349c0130d251a0600986808d63004c3584031802600c26d0c013244d363e0098d8e81af004c06b4d9f80264e726b2c0131b89) (ReplayFast.packedGroup 6 0x217629391aa868f0324296852f0a360d1c37785070dc611bc0d7870910ea21740fe8d4b0d3230148d08a2290bb308c377871f10ba223c3e8904b11ce155c516910b1ef9223e38488750dc6290c9fd82cf1885217618e89f888df0324296852f0a360d1c3778be308de2eea34cc1fd0762058a237c7d121fe2f24326871f16d63b3a1a3c347019206bc29387050a0e0a045c843478e0a0324283828105b7149c5f042818ade438a0d7c6ef0e1221cc8ec8315056e0c8c16d812727d903260648b5d035e0a04064936926c106be0648281035e1bbc383887f0fc20d1c4078c15037e0c8c5d14347952e406c57741af8e0a4cdc06481af068e337432b846f18c50d1e0d7869901920a041a3846f814211bc6838cce88df032464843478dde0d1c2378cc12242189a237c6ef0e0e21f441988751342283c626434798f606fc7c28b8c835f1c1406482811a1206bc1a3846f0cae318a34cc0c905021bbc383887d10662e0a237c6ef0e0e21d441d8705060a05841a3440d98d60252140c0c917f506be94e929a82c30a0416540c98d321c3443f87e1035e03241498c1512f2343a064c0c902c206bc34c9213137e504c23741af82c2032438283050d321c3443d887f0f461f8442e82af035e223c149880f182a440445b840d083d22de20c8eab02563eba447c8b9150a2a3414e918700362a043028a7300ea01b475541af90ba1c3443f87e1012a06bc60a82a109d506be157870d10fe1f8443d875f10ea20ec38288b7150a29fc53b829d11e623d49f89187220218742008a6f0cee06bc87e485d8e0a21743278a830c9a093453a485d8e3e1c1442e8c6b14de4d5c02884851661217638f8095150e0c6c1508b3726ad1a660648b228543193c6fc41618e0a4cdc0b0424d890a01420b0c0c90e0a0c14386887510760b2c0f78e3d16b103260b086ef0e0e21fc3f0824d01920a8414e85c1167513e64d882c4819309343248161127e1bbc38388750f920a8427c85c11436032463e44f98e0a0c1432486ef0e0e21f4419887b109221d438f86e3039649b427c869915424fd45f946999aee270a27cc4f90c0a2fb49fa8aaa89f31814509424d82c20934377870710fe1f8443a87c905421a644f581b309f2203c54c469982c20934150885d0e3e285c557888f17dd10360368ba5044d0a86913893e82c3353c49f824d0dde1c1c43f87e110f61d7c4248705060a058491382af15b2192414e926d0d32440433b8543080218141f4840d154a43f44d290fb035f0a840d7834c95b309345b98ad882c3353c49f824d0dde1c1c43d88490e0a0c1491382af16ce49b40b08aa527ee155c5bc8a8d131200ac5fc86fd0c0a49de1ed854325b92a961828a950c0a150c8fc806d1d7617b499041618e0a0c1429e816122020a5c5524b6797ba2dcc5b352278e0a4cda812c6d30a86303a7e6c1fd05953ef66c28e6590f23baa6a7c93f0e0a0c14635d16d1a120eac5464beb92662e125b2c70526412a4e324924a941f06fc4654a0b8bda0b2a503c07700863f32126c24d0e0a24fc99b8a07063a1bbc383887f0fc206cc237880f2825281e5b2824d0e0a24fc99b8a5b037e1bbc383887f0fc23e1440789c0849b1c1449f8b6515264cdc377870710f61e8c382830503962fac2a1907d0c0209340da8bd7020a3ef2126c6ef0e3e283c4e18a071416284c327806d041231ac313824d04452fae382830514361bbc38381cb10fa20cc43d87a30e3e2a84327831f111e2eec0368beb21fe4d5a5f5cd4b03de1804111820917d92a865538a9f036a01b483e932f1cf62a848df8d4a97430eac4d84b65927e1c140288a938c1e24fa508c31d08dd24fe6a7893f14221bbc383887f0fc229445b684eb0691284650886ef0e0e21f44198a5122e62faa49fcd4f204a2d94377870710fe1f84666893f15264c645d04b659a9e40941a38705060a49dc2098542881f087487c43478dde1c14383887f0fc221f4419887323b221d441d83050ade3424165929b22da39940fd84c120ae0ad44d88389081e0e9c2758b651d660b6410e8346812b0b2c04a916ca04b2fdc6a7c6ef0e0a0c143838875107638f40f782ca974b07bc990488f8aca4d5a0b0c705060a223c913811d26c6353a064c1050ad203240b04aaf8c9e19245574ad98e3e1bbc5d28ad90c4e193c8128a9896cf1c7c5578ba50c9e189a13ccaa317ba2f6413c8b66a4e71b4c607493fa4e60c8c49f8aeaa6e71b4c60783d513614db608d811d2779489e447811b0332489a909c31d063626fa812c323127d058e470816305161b740cf4a5194a206cc8128bea962b1b5c58a46cf8dbe484a2fac6cf0be9228e38288a28eb7147c3ad50bb8dd642ea76ec6ed1db913c635c84f08fcf144c3f34b7196e2299e6848a66a623342498852979a124a5a81bc6511c293f3e2b780209ceb03b473a4f1b80fa3c6a714c4a31c51341e2b08d06827b01f409e41698dca05a2657c6df195d13e618a84f88c4f15843134dc18c923f3a58ac6db162913c639384f080170a1c0054bcd8ace3702547d0371ba91fce07087f282c723f40b14a8d951e0b2a528ca11037e29424fac9f506322a324fac9f5062e27224ffd37d023127564ea831f062e27fa5c0c319137d275654b831913a92d9618a8b6511e62e849988b8096cb0c545d1933116c92e0e18a87312612)) (q (ReplayFast.packedGroup 6 0x1acc268cd0d09a20da23b7c4bf04d618342fc86070e8e04cc359823b06c646dc4638b1310ca4a5429c44bf9532186c25f876f0ba62aaa3a7c94f0e9d1dbe25f875d026509ae13582ca897f2a642a04437914e1872135cb5303fa09ac30b43cf891a0e9c28b8b5684d709ac09981fb01122d5c1bb83cf054e2de21e7c13303ea07ec0448b5706ee260421b85410ede08ec1e7819b0e7e2cda21bc4bf0f8a10dc39e91b706d12de60fa81fb0112260448493a9058e387c1078fd9087109ae1358b5392b62d4c185426b84d62de4337848c96f307d40fe876f15572aac30e4b37839202ec2ef4aab8e8a459a3b7c5410e8a08ec1b191b703361dbc4fbc23f04e5253e8ca8aaa8ebb4564261426ba55e04cc153826b054a123424a856d08b603140c647519d3a0fac74d4139891a079c3ae8da1003904ce27181330272253c9d08751166e27dc181853f0a162c94315844e93ef1d1c5bc494f827204cc4a789f706061a84592c74709ee03b44e08b4d1a8218624fbc94f02721d1c5bc81390e8e04cc3518dbd0a760d2c54b494f826604e44fb83030a7e142c4a74a979e9e3dd430c49f78e8e19741b486a3058e36f436e863e93832d346eb47639dae08f20b2ce4f1d0a059471c4141828218fa314c0c1100508f631f864101120cc211dc3030e8a0da2099ca97026618a402187bd25924e843a38a0b00ee0c0c16480bf0556039429f850b047608f41b38dd30cca0c844ec89bf1396270437787070ec627da314c75102664b249d0853b0fee142c3148359124f083c227462982660b2a227c44f124e3a4c10e90a2889f430c8819094826717b4099422f845e08747db422f9f5204847fe41338ea22e541a882c305fa14ec54b8b7b171a142c4348b370d421abc07684d10aae460c0c081991a1a4e445a68239089e2e8c1f2822f02662b8459291c7227644f487b8629183d08be593806d1ee63ac47548edb045e3b425d1ca97171a142c19f85d70c021e64973909b223e17c25caca970ea21d1c59b8b78971b1d1c181834a96f714ec59b8751152e07d40fd866916f6142c4348d1d1707164411f8dca96f72a5c59b87510e8e0c0c5bcc36316a7066c2684b378ea20d6459b853b06551d463a883030a1614fc54b894f8e8e2d4c1b3894f1e552dae43481f503f62d9e334823f04e63b4c8214b538d662a5a3a8ca970e8e1d425a6c449247517ae2f5911e9677174c59d4b27964e3a825a1d0fd21f60fb475547918f2232425a0c9d526752cf60f3811a96774a7c1e24a9789c604e2145c75907760a2a41bc9f510dd04e641b8a9705fa04e4382853f0a16079c08d8f2a8f333aa47508e670f323b1a2f8c5f1043a2c9e86f83ed21c12a5e1658837164e4ea41b0ca9706c12c9e09c8705164d2cde8f489fe965311b482a42b181d60ac22cdcd51235e166a2f5c5eb1aa12c9e30e81fd18352bbe6cf837703f20f120afc6e702bd2b8660e90a918452b667548edb0c523b52562cc0b06c51d6617e875895770eac1de85d3154906361d3818c955714ac28c8ca2954b0bf43ac89aa950b0edc2464a598bda2fc4523c2c90dbe130a51fc45119fd28967998c2e86ab0d5466942558dba0e1a0c9c1f304a904e696f8aab05fa0c0c0998193148e28fc09c8a6c82674b7c60b8a251822308459481b502ae04140994a3f94b22a940ab81051509064e0c98a3f18fe06d463f8c7124de2cf2523cca30272291a555caab25be14ec41b907d155f33540da8a6c955714ec2154aa5821a2d4a550d0551fb60da21aac3551979053e0a1814e95334ea41818745106e0d9454bc1e7067920de8db8fda827306d40368105119620dc09c4a85902e1e0c03681348ff70da43fd83648f2329a45d7879119751e763ce8a4c950716848184a819a16268c47c4a7f8a362b8a4e3c9c70ad615744e649c7938e157c5624a779b1a16c46934a7597920e5c5eb4a57967e15a44f641698e1221d4981883b02d1290e2788ece9447021c0418df691db4bdc4764a178e46239a4fec51f119524864908f3093f3021c041827493d707f433782c913d61b7493049eb83fa23f416489ab0dba07fa436c6e30e0e21d42d1871f10da45724f2c4a10f890a261c8828893c301443a449c38dba0af415d85d507520eec017493f86464c1a49ecfbf09ca0ef44d548f5986e144c61948b98ace2b1a116c043045a09da45bc1fd11fa259c16283a5076a26c2237c1f513550d1e38f85a324510a2e33582c91c4e0a061d489b0836f19ac71341af914a0a2a0c6c6cf058d0326064852d199e06bc0648527167e0324296852f035e141c0c681b71aae2c9a0dbc52d0a362d0a0c6c281019214b4297851b035e141c5918347169a27940db831d0aae06341c48d54868f146c4f083470abe2d021a3c31d14ae192c38f9210850303242938281035e2cfa0dbcb4325622c9a0d7c347019206dc293852d035e2e221a3c0c90a4e06dc5f042818192141c3828280836f03241a3851b0a5e14b40db846f035e1c7c2838b9505c246e45bd83b1127a31e42ab88e7063a0c6c4e741b78e0a032428382810dde11bc38488750a5a14bc28d83470dc622dc0db8903157506de38f87d1147606dc4fe8a2d24f106de377870910ea1c7c6d983891efa155c0db88e7063a273a45bc71f01922b8464f8a43036e157c64c488f860a259a1a3c0c9068e) (q (ReplayFast.packedGroup 6 0x1124350805d02ca125c0158d43034a48d46e985f1144d142e3ac830305fa026430c861d0dfa1d1c28586d70e4a03d420e859106a2003423591bb1b7e00ac3b8917f0a0916463d686d70dfa0d9c310920703061d342f3898f256a1412285c3030c321874285835101aa0bf402787470cce1d049028edf2646150c2eb833f0912465c4e0859103ea07ec5c14591847208bc3cc450b860618743a3836701aa3b7c99185430cce1d0430c804f0912270424b8029002e2d9c2fc44ef8b52197c69b44bd8e4a16bc273438b8b4e139a1bdc735251103561c5804f05861d64181809906f608040fc85cd01aa150c991886909ce186c3a38573111905967588e3902ca3aa412289da81ab013c1bd82010ba607e406a87590132004c069c0d31aa90dee06a804f060618743a3836706f6150c9918b6b0bf2125e90d8f2a86f7026418186190dfa035402782c30eb20bf41bd93c5256e32dc54c8d8e86f70264027830301aa0b0c25084c50c321bf4069837a82bb091c57283ed02b6001c24b815d1f010dee26191eb009a0dea06ac0d50e4a013c16187590606026425e820103f216a432f84e70c3615cc68e44e79e8e27c401744bd8e4a186430e86fd1bae16bc3438820892334348be40d58e4a0264250804f058612442d486e103fa080405582fd085a0c0c264861b0ba61a1c6aa84e109ce13bc7b88b130c361d1c1b386a125d6035425e850b024204ac7ef821d1fc1142e2858f8d043a3e22285cf9b024a08747b344bd944e39544da850b1c8503560368e5501aa39e47448e7f1cee3a0425e8e2e81ab3e6c285811f1cd2398c72c8e611cd638ac23280d48a17001c7208e531c92392c25ec46701ab382c3f880d4892f3e4c1f68f948923013c04c82c3085a0c0c30c442d8e4a16bc75243f3836e0ea41dd89aa809f0c0c027875905924a742a1932305fa0aec493413380560f12027c38b06061d642168543048604cc02742438d2624f2027c2c906ce0bf415d820f060610b42a185070dba1b4c36c80992136013c1c484bd0e82189430c861d0d3a124470483c9009608dc1f987f510f6090c8a98aae8487090c57a404f860610b42a182c905fa0d9c15d820f0dba1b4c04c86190922013c246849701c60fda248c2c9057a486c3ac8aa50da64d0c1ed8f5323f910b618182c9085a4c8c248813307160d9a248c6d30db21b7c9ed844e885b0bf404c82c90da60af436f84c10e7a10b41b3877115e6067492b442d8da61b7c90d926515e504ce3a3848c81330264099807500ee010c00b81c501ce06360a6905b06cd02660998099085a1d74181853b1a1206348b6442d8a82026604c842b860610aa1eccf4b1b0a1c72145c5b1077e3db465b8fcf202a130204cc099051616442e982ca851702641ec861d0eba174c1454099a75204cc85e850b10d20f6424685710b2219ac3a081e7023602641ae8f2a813304cc1ec848d0cd615c404c8df512ca2a342e6842d22b20e1a04cc48d121211b422d8099092910b60f3848d0056124421691f71fe51d761ec848c8b2318741ecc5910a8218341ec81330b22150429d85b106063424165818d058e4adc36c8e868bd715bc0bc8d090e8e3b7c1d3818d1b0a4dc41018aa48b232e342c845b18ade15c41df459187b21d1c099859100a216c47e788c7098116c6099805107b21d1c28583bf10d234022c8c3d9026615bc2b88051077d0f661ec81330a820c0c8b6853a87b316441ec813322da4b7c515459187b204cc18190bd0a1628aa1ecc1330ade14ec1ec813307f3183402843d98b220fe409985710e8e47a416392050da61b7438d86190e8e1a84359876f0bfe0da41ec8b128b230c0c30c83f905860bf439c909b0bd60bf409985711a1a046c35986a1060618641fc856f25be1cfc3a385b10eba07d40fd87f706ce16444fb47f78ae21cfc11f92e9254a123a3aec5711a1a046c2eb856f25be0cfc2fc93d325f608e41a892050be21e622d8cb251e550fe616581330ade4b7c177c2c90dba1b4c36f87f70c321ce43a386a10d660fe4177826b22ca2d321fcc5ef089d09ae36e86d30dbe1d6439c8caf05de05d41b34133826609ac18183f90a8229621fcc26b0eb20c0c09983f90eba1d3c2d848c78dae128c02688a79dbe0f0a3aec1f90ba61d722d8c26b07f2229c3a3830305fa04cc463895f0b6238242a088689533451c0069245240e417a2d8c13304d60c0c3ac88a707f2231c02686190e8e17e490592b705e216c476f86cd0edd257e02686190ada12f49e292b7196e0464153876d1bae2e0c79548c784d60c0c30c826b07f2229c18182fd026615043fe84c30da21b6c902876f8d42447c2ff424380da090a1fcc26b118e1dbc09988e104d61d6494c826b06061864453876f05fa0b2436986dd07f1253e34288fe87f30fe424bc6a1092d231e01680191549229e099826b114e0c0c55d861c8edf3c2c3b784c30265229e099876f0f8b3ca4246476f84d60c0c2a0475d84022604926426b941609ac16543cf8cba1a144af426b879e04cc13587250edd0f3e099875d009a0f3a3aec1330f8a1d72315c1e30c563dd23e2c13304d64eac246469d8d3a5022135c26b05951dbe3a387c4897f2b1411d426b897e04cc3a3876f0a821d3c4348edf04d6229c02692b707562d5c9d48000914f04cc3b7875d8a821d723e2cedf0e8e) (ReplayFast.packedGroup 6 0x54252cc53d1e5528ce31f86410b6a10ca515c121000d0de62d4865f01c22a34162837706f21b4c7264a01806218fa3aad0270ea927de35d850a84f309e45ed49d98eae217c56e49c18a9e44c424e8c6c936b1bac3778b38931f012c3b749898dc6149c24e8d9c92cb2ddc18c8a1a92bf195c32c8ac68eab316c32d8afc8be317c455885f10ea9256e5bb82b71645250638488751d9e43543288b0a927b159c6b14129a5e6130a093c1290262049c72f41299cfa04a47f249278da60f5c60740218e7e0082488c6fd0a620f5c607842c920f32846da8c9e918f35cc5ce863c9103343c2af8be926820c8c5a54821996204345b047fb8ae216423fbc12b1f811db608c8f2a8c6b1db431a479995c21e623fac5071a7e1d3a3cccfc3210e04ac76444498b6e1122268c7f50f3213423fad12f1d820fbc89947f1877a2e823ccc3f107d63b0a3c8c6b9120d0eee275839528050a061dd82808f13194432c89d688930cc4224808704791dbe3b7805e8a2f39ec28b90768edf029c05f91f68edb0c5c18d8b748ebb06fc5fb473ba4fa334a31aca9b062a2ac212ac6df04a917862f0873b19bd10e62da8635087118c65d38bf306462d52224c68b0c6e18c42244757992a3e946484755863a27623a2c72116951cee328865718c9029605282708d57239c5ac469d846e345a343c8d104562442340cee1071e4442312c0f10cbe1db472645f1863e0c6c50c45eb8e462ec22f0c6530ca231622a6c1990a99164639287888a2f0fb483c44bf936218d425f450b8dca40e2268cec707da44d225fc6dd087226c224bccc70a3e322223ad33f1969050611b814088b732c464b8d4914d906a636986df03523dda224c5b5047a46bc34844398862345a1fcc67319ad0fde9ca8c5a87b31cf41af817a87171c8c5d4436386c61954329865115910d8e1b18af90cb6315a1b1c6570cb22b3a1b0c87b11164b34177430b99aa32fc2bb8cb08557276c5858afd1a2a2a72152c6d30dbe4c4a137c6d308260ff460741398bda0b22027c4e3009d025613782770cc61d5a027d3a9009e48dc09c804f012a0aac4ad82a506150aae28b804f012a0da4155836306c10da616581fb16ad0d8e09c81c3012a00b424688c5181a377c11f4361809e0d82155c0950272026439e835f1b06123204cce310919025609c809507f2025409c80990e8a08ee791848c8133000409c804f012a2a3404c898918d6186c01586fd24ed025660d804f04761d1c1b1813906d2071495280952506123a04ac04f0272306c11d874706d2070c2a68099058e1b7c36980950a86495a11dcc1b0272013c30e874504760d8c152c1c3067906de3aa9010830711443a04139809e0d0c9d482ab0306013c09c83290d6608ec24488808273013c155874502723f340db41398c2e013c16381830556013c1c5866f05760f640fd809f1f5609dc152813887e706d452743d981321be436f89410716145c15e86df0df226c49a183db22820b2c3a2843119f212fa1c5c745036f06dc56287fa85574ea415543658e1e12f2177d0e908ea280a155c2ab0e8e013c177836318160da2177c6b305570aac0c1804f05de35cc23691811542125439d873d01c6116a177c2ef0556013c04c83dd1fb60d82177cb2905550ac62e9861885570aac0278099204a0b1a155c1830ada0ca404c8ded0c3906de15887fa830b28cc5009110830712349d48183055634340e48d0d0e8e013c19e836483071d1c02784d081ab060c0c2841d242a151a027c1b701aa013c181809905de150c1c58ded1e5d0e2e36b8de3074e407c36a86cd0eb20c0c02885eb06a2120434042efa3be4c8c43441b781aa0bf404c86d70e4a1b340b2800d254a481c24740d581aa013c2b883290eb20c0c04c82ef1e460d741ec81b7058608040fc838b0c350bbe18180d5009e15c4194861c81ab0354359848c81ab013c06a848d0606014206ac04f01aa16c49e2848d1a1a1d1c70491f723e5035602780d5060602642a1826b8942378a06ac04f0eb20c0c17e8099091a1d1c06a916506ce2c5c99c8fe709fa1dc40148017057a139c30c40d586a20354246804f0606026435786190d4209ac1fb85e101c60bbc1618f4720b50bbe04c804f23be0c0c99182ef091909ae24683510e8e013c17e809904d60b24902902f1c5a3f9c0a9940702ed035618182fd013211ac9a386190dfa10cc281802b25b9013e18182fd0132013c1a780d50dae1c94366800d02ca0dec2238ea286f746ec96e802b23510596805802b087103560278759060602640b282c301aa08040fc838b0d66186a0d2c31f011e4d2a0b2c04f0eb20c0c17e809901aa0b2412181a50a8605941f941a5860603543ac82430a86013c17e82c90da602646be8c0e82cb1b4c60782bd0c0205941ba858b25de032c08a8af282cb1aac9ad40d5809e0c0c9c2405d86ea46d2027c0d5009e0c0c17e80990a1608040fe85d30ba2017436b87250d9a1ce40b28351001a46ec0d2802b26de49c48c441a59d464b720b2c73506ce0dec90380a280bb02643ac804f0586142c06a8ded0ba607e4100830305fa0e2c7518f710c361d1c446805d035a186c991848908921a848cb8b25047e08bc56c879080bb142c06a830301321d6402782c3040207e41c5861b0e8e223417e8ded2646174c0fe861b0e8e0d9c7b88ea31da6)))) (q (q (ReplayFast.packedGroup 6 0x450c52683d188360f42232c7010dc21404172800c87a319c46a043a597222f8464690bb167d02ae0558163015623f41d28b64876b149c1bcca29172231045208c950e460c6497840ab9d5e02ac1bc80f1019209e6302804e83b30c5c5c840ab83b21c14403870507a203c485981d916e211949d080ab159a0ed413c40ab919a02aa13cc2792166137c2b38c670e1a2b4c43d875f17a631748ed8c6289bf2b34386887b0ebe4d5c5568a9527ca2dca232c3d101e207645b88705119a02ac23283d101e207645b890db159a42cc9ab84b59bca468c8ff84b5062e20dc3398bae896b47fc583845b96522a1a1e8ceaf06f10ed658783d121b6116a13cc70d10f61d7c43a884d04f2276464a4379830a0de41d2c04f076a0e944d54465a3464eb467288370a4e1d5a1bcc705258a032418286d906f1116e3758ece86e7374422741d99d5e07621b0c2970d3507660c2870500ca352c0ec804f0c0a183c1d791a301e21c2443a90b30dc605b458288552656295452b8b2914790ace2918f3083b31c140c280651a96032407883af03b22c8c4f68a87167e2cac291870d10fe1f8440781b916a90766382818500ca352c06480f1075e0e24377870910ea21fc97b87e103b20acc1b0852315822f0c8468c148567343c15943619a9612dc0ec432b8f0e1df20ecd40303b10ace4ed8c151435076656e8c1517c106160708001019104d64f68b3f1232149c35d893280cb01940b68755026a43b409e416d82da4c7c502413d827a1c8c76786bb0dde142c0f98a86827b2c6c54e86ef03e6290a09ac755015327ec5168ba9142e2d62032c0650152013c09a872302da28a430291a3027a3b3a0b6c3170632276a09ed2c90c8e45a42d4860f028104d65148b91163628145c28a9d0dde0c7c32d8527020a12d2054c0c90c5603c44258337060a02a48e28bf1055625c4687923323a2054445540a981e2183c20882af12e1019603280a91c2e013a054c0c914f20b22047c65d129d01a611b903a80cb061416482bd00ca04644ef80a913a901960c28a6d18d22c340478aa5176639b417782c9056a090c6588c9709361b9c5b086f5136e29b4410845b020a055c287880d102e476440c88590f061e5410382dd09be0dcc09a816d03b21194032806902790aae88790a4830b0b240c2932106560acc77082ab0e4642ac3128ba88557013c1b090ab14523b8430482aa86c3013c304836285670aec10982bd02323b841b0872321560acc312cbeb17210d863aa82b314523b8437190ab1d9e0d844fa89d3107e24cc7bd8ad28567321c66b8ca914c20acc5ac432b86560b240c29321009e0e3c36f92f30da63b8427284c30e7e1cf42ab85070eaa18944ee89fb0d0229fc58489c68d031c1c439881910ea272c54846258aae3b3a195c2c9030a4c8402786df25e60ad477084e50986155c28387550d0227744fd89d30e0e4264104887303e6476485082dc830b0b2415e82bb0656013c30288a50c1e03c40c286dd057a0aec02788a50baa1cfc8e6432b857a046415d86dd0da61b6436f80c9060a03c453c8625114a011c29f832a896b1c1c888887525ee1c8c36184b517210aae1558ece93bf29b46348b0d10422e044ef42ab85561c1a53fcbb1153a35a45d349df811e3bfa4eacbb314da32fc4108b8102863f424e3ca3b1dc2271c39889fb13aa429c53f8a9d0b06276a4e3cee1071e1d54767855713be271c51684f7257a28c2155c8750e6243bc1554b839dc20e3c7674b8199c607cc5864b09929e140c6eb46e98e4a1ba2249c0bf09252c062b782c916022b0e2fc876f9586017c024876e953308c421243658cc60d92055c66b170102a605580a9002e2a622f9c5f30421254e6b989530c812ac65848bfd16122ac25c0cf9d0c35095e14b8256906f195441b442583be1092564c27103c62ce2561c2d32381249e68485df07660e8c237802e84ab158c2b08ac283d70f5c15d82bd124e0b0c12a8b83005d029e2b78ac916f6017c05380bf23ee47d2053c0a703d62e025c1c41926b12e06024806096f717e44704b798a3e36ba564c04f16e215bc94b853115912c065b88c6b252e299c1618b008fb30c543ec49b5936a4d5a5bad04918c12dae15b898890db127443649b5936a3b3a5b3cc510a4230fa4eec9dd062e2e02558c29715612d4e0da887d10664cba5a3c6dd1bc12a2e18f831915152ce69af82c3089d2cde11b8dbb259127360f9850a93971bbc2c1912513962732548d12515212ca6815909f24d9142624d85091799073e14e81ce91bf084c7b893d89073385446f8838964b329c6424af9845237ba579c3e9009d2b667dc80f091130c8c44441e1872e0782567c19f16ad29e607087f101e1272e8f689ca937f330c52f81b917e9237e8ec8cd88ec717e43b14837852e27ba0c2cacd14520ee43718b470e0e21d443d930325ee212446f8837222206144e989d50ce616942ed8209230e0a5c53c8157137d0ace104810d05652a465488583139d2b260fc8201002626041d8820a931f017c4c791f2958f23846474a039406286418c8b74958b0b242b882bd097e027402f4abba05230c2555c0bb00e52a96634856b14d91dd6372877482b71b6c2da83c30989001e0ad93cf000d2a86095812121123fec8104a9b8a864c8c7954a5982320ee452c4a03863a0c545014a99817e) (q (ReplayFast.packedGroup 6 0x1c7c2bf87310b46192c38f870910ea1b941488393140a29045b58a4e827b04d409e866f009e05b42b683ad267a177a0b6c70910ea013c09a816d14d24b0c2428ced1a2a2eba0b6c135027a05b439787310e1221d42ed872b009e1b942c186e50e1221d44e383650727136c5cf870b17210d96439881910f61d7c09a89ed140a22d45208a4f056e26248f685a1149229949ee86fd07ae377c62784d913620d920b6c70910ea0e4c0b6838f0afd05b697b8651192a33945358e8d197904f60a3813d0b46192c09a8db322c60e240f7816d09cb15b4272416d8c961c7c0b6857e828f1aec35c86ef150e2d544f689dd0cb215944e6413d827a05b42be870910ea2f9c18c884a827b04f402781350fa245342b687471dbe19ec5f3918b14d2051c5a0413d82da04f22edc485009d04f61c9857d0afe1ca409e457f9d9e49fc5209017190115f6393872d12810e4e027848502690c660f988c085232cfc5a5852710d9053e32c8ece828f192c32c814f15cd04d609a814718a62ccc51b8bd303720c7496a93ec828f051c09a8393146d051e27781ef05221944325804f067e0c6412084ef03de04d459980df0dde18243848c5d10f608242d087a31092176c11082231d0609fc06c84670cfe051c151431989de07bc09a8319141215f218cc135063224643ac84ef03de16ec1b18290863304d427781ef063215f68138290863313bc0f7872f21321d8209ac1350632110e221896486f32fe418e8a64863313bc0f78657052343b44604135809e13bc0f786f1052204d43f386bb0b461c242be8a68826b2d5409a8cce85230de432b84ef03de43b4460909905220c642bf47e78cae14b44a5457f974e2c6c815857d8a5a2d4a148c61f14b629ac4f688af14ca22cc81586ef122214b44bd91c710f62924148829f0afa15fc3af9301149a209c9da43798cae13bc0f788b10d761c2443a883b0b920e5c1bc46f189de07bc3f386f11233182402746f18cae42648d186f119cd22c632b829512961bbc59747e7809e19ec2ab86090cae13bc0f790991182299418c8bac8f7b332c3ad8c8c8f2313bc0f790ed02da2302159c39505651d86565831f145d1d665458a36851b00ac14646f18b460a52277c70500ca4c8226ec94f059111be2d78d2688d315ac4604443863a0c5450243f383c64f9a0b4c6e302d21aec35c8e02871b14a41c643b59896196c575438d8cae0e321cdc1430de10e3669183910f21098628a826086e70384277435b803211ba198c2b924e5058e0fe816285f31bfc17c428d804e27c2130c56509b907c619f925c83d71c8c458418d8a3e1d8209ac5a3220904a614b825c8213333c3ad8c9081bf195c3288c6680cb013c06f934f026a4e8403290db025204245998c41170a1c8c37782b7031a318c2d189891891063638280df27420b2436e80650596013c9a781350156436c09481091666314c7cb8875103e319c77c8c410a4e34841c486ef1292198c0c6828d069e0d641ad89ef0ce2312431f863d1fee09820c6c66305960b249a78331001209c470e86230c2a2b240f5853c82134d3c32b88cf12b2320464a8b3f17223e5c29686ef056e21ec4398f63238e1d7c8ec828d05220a7c526867108d20cc46488db30b8e0e341cd81f10432042209ac7050252013c06f934f21b64e8403280ab16b2267c62d8ce1198a31dc77c902b10ea21f47b1880510660a3499781ad009e4d3c9d082c90dba0af40c6808b0c46026c222844314b226ac1c492388253013c06f934f2742019405582a71c4a1ef4311838f025204d4293891916662e1462486ef056e262430485a118b904d6640852d06e504a663b837281bf013c9d080ab0dc643b406f813513961c2443a812918ce28dc5c28ef909b504a605581352742013c4e5870910fa20cc1da90ed0cae1b8c9d0804f13961c2443a89c710fa20cc16482cb0dbe1d6409485070a622e0c7a8932f0fce0fca4e3ca5b09b62e9a1dad0ed14c2386c662413581be4e8405583b5274202ac5ac8a61198a321c815887d106606d44fe40df80ca04d49d0804f01be3c2c4e3413593a643b49d0813500ca1ef42a48e25054e013c620852706e504d632b8135119e1bbc6408a4120322e424e9d3a121da02ac5ac8a61198a1bbc384887d1066386a4e5d1a3158e3b822c1ccbd14d6456c5d843b5876a0de61bc86ef167d0ed651483b51666319c51b8b850dde3be42938582876b28a432b8135072e348437783b4825304a416443318cc60024211809b13960cc46ba863c939700ac4d549c78826130a4a7c6dd0c790dce304841306e5230627889f71d9d07662b38397266624ca032d3a10e0a0194055875521b6230445281f309e2253c640852d03b24d5a4a7c4f10a4e24649ab8317170924663ad89330dde2d52460d0db01561d543718afd18ee1c349818ba90e462302452caf515a61d6c56e4859872e0e44609484d872e1722032c04f00024d14032484b8dc61e5442a4817862e2bf23abc75715a5203652684410ce24e5a3cac72115d11e1e10682fa8f0712841d5925f077a0eac540477d8ade005c02f4767801a0d3c1a147578cb6194c58546f58ac635b2130c17704c20d9a26fc87b0ebe21d440284de8d87082464640df8e8e0a9c3de876701be02fc75c468181ce09da312d401083e0f2ca0a450fa14a431410c90f889bf) (ReplayFast.packedGroup 6 0x78e392918c83b3026c3be416d8e4a198c778834482b71c947788dd6828f19a40ad84f70d3e313c31e8897002504260848039000203242b88768827b4a2c1e2410980020324330872500721c1485a40a78cc215c499e840b08620da2000c0010e8e013c01c87050212141c0a38d090ade4d3c09e84c11ff2029c36b826c828f2174084c0010e8e013c01c81090ade4d3c27b92b11dc21c1c43a8873107620641c9413d8e8e199c1d68e008213000402785db00ca07bc30491a30e0e21d441d86e502da051c6c08657188231244768290800304f4032800103f607d40f7804f00720424684856f1302004c95883891dc236d4384887510760a0c886410990ba04f4148813d00ca07bc06f894b0d761b1c386887323b200040848875107605b49d9909903c638f443e883310f61d7c97b81fb03ea013c14681d918ba252413784bc851b436c6408c41192a256463a8a4d265e4edc9ca82070af61a0c0de89a6821304f403281ef0e1a21d441d8e3d02110a0e32b8c6683c704f4386887510e6206497b816d03c607646298c4523da31220f1cc8118e647b463a40018b7600e409e806503de0004283885d0ade4ae485e8ee10712241a000c0010e4a04f42dd836300ca00e4027870d10ea20ec0f1931105060b0c58041e3827a16ec1b1870d10ea4bdc45281e303b2482463341e3988236bc64a400180021c1409e806503de00e40f180a70b760d8c084890b165d078e01c8705027a16ec1b1800100ca07bc4a585a3014e042209ec04f00721c142b882a101420c3409e8591051a0acc1dc81e2851b02141ec8422827b1c1401c82a1027a21d441d804f061a0c9c2838ce5077219446c2834d0e6a0d741af8eeb118a07bc0fd8087064a2d5c9b9828c864f013c0f18d8503860d341ae835f0a9a3bac46281fb010e2d5c1d0840b08fe104c193434d814219bc2b88e3122de35e497e800d08260dea0f1c04f061a078a159c04f069a15c42c882b306d10d3621883a10b6a48ba186c5711a122d120f1c66f0ae2013c29e841710d21d046c28d4506ba23140f1935e85670d746c242a18b7600e42b8804f027a21d4439881f10320a84330859105664c443e8934f06ba3b8494581790ec604ec338830d106e1cea186cae315ea2a1c8f68ae885671c141a68adb027a21d418682b2869b0d3409e887507363254669836517610e6e32c9208869b0a8409e887b0ebe000401c8b0b15ea2b7432886610b76341c04e8ac527ba1d8a150c13d10e621d401c804f0542141c1a683ad21790d363828adb165e0acc37782b7224a42cc1a684af25850a8601c813d10e6206443a883b009e0a843e8934f072707bc71e8cad16ba333c8f68cba854304f443a834d05420e6c1c98a86873720ec9a49125175d0e4e377834d21662a7458382b70b46262457442a18ac24b0c1508af486cb1584892434d90762b749a48c90864f16348dd84fc864b360471e8496827b1c3438486ef02790c369439124856714b42938b88853737c40bc41098212318a148cb850497233c5c8416d966605ae4678b3e828f1ef462e413d96aa2cbc294851316561f445a441358cb2273201cc13d088600e4372838f026a05ac377870910ea21fc3e487e102da19440a3885482db2ec442b8e0482d704f4221838f026a00e43728b5f13da2d2c328829d0abe35b209ac039027a2c8c3778134829f0fcc9f4414791024c1a09acbff14362fa4328932c807304d409e80c90cc210f42dd81470482053c38786851bae3d3c6ef841b04521214451844302d6092c294870d10ea00e43e492f7103e37bc5cf82b3228a2e440b686cf0859092e221863116aa4ee49f6416b8886286c5f48bf316ee256c1cd9152829f04f422191a30e1221d409e8135028e053c125829b10fe1f8443991d9027a05ac148941523ae2992148c87f0fc221cc8ec829110fa20cc43a87c9027a04d4687832303722e7c4b6816d0fa227f4a01416b82d6332a14dc87f0fc221d440f92f70f1e09045aa8b4b120227b40dc8349069a25b413e8b490fa22c6ca018b2f02860c9c433878b1e621f3c2bc85f6849704d409e86e517f2286c5f48bf30b422c8c40f91a316ee4e4c3d38be5093a1f441d2414f827a04d40a38be723461c2443f87e110f6212443a92f7048210f42dd88a3029e00e4125941514ca475c665424b827a21fc3f0887323b205ac294824b05230d240dc8cd91409092e43e88331cde343a0b5c63119b22e9a01ccbe710fe1f8443e883310ea1e3c5aa8b4b120227b458d852903723d340a1935d12520d340b585790af60c9414d8038829f03243828bf916462fa44928893056619c41d28ddf0d9e0c145674147826a121409e80c904963d3c0a785c10452051c5f3870910ea1f24148830d153a19640f98dd885231d1486a8a86829f04f42e0813d141a2fa455981470e42053a125c13d0b82468c38488751076092c43f87e110e64764148839306ca2c0a1c9cbe7071e43547cc8a9c8523468c384887510760a44125d1a3027a2acc1258f7b26510d9653292bb1995092e32c81f31ef613c45de8a1304962fb2148ca8723461c2443f87e110ea20ec7bd880f13ce06e45a7416da8022e643f58a48827b04d4027813d0d7a1bbc77089ed0fa2295c59f8b2f0e1a21d497b8e34827b04d43848875107604f46d98e3d071207bc272813d0c96))) (q (ReplayFast.packedGroup 6 0x1b7480f91770a0e387c1c4814700b607bc0add1610e19051e2dd8bab059100fe04785d70e0a051c242803f02b60644684901f1a4e04220c8c3a7070e0f6c131415b828e1c142eb808f007e12046db8ef1021100fe242901f091201cc240843d02b21a8435988830f5a056c20d9419243e36dc953891304c61fb4210836b08ce132401f875307a5056e00691d308a6378a0a3c4a309421b7c36b8667011e12148a584811b6e06440a38d091301051e08486a11b51023e0a3815b0c12023c2d786ff0e4a1ab2047c6ff0b5e01bc34284a1011e16bc3928c4f03b247220a3c0010b761c1408485af0c1201bc182856f081a0b2c0fd814685bf3af42a58e70857711d4654423b92be0ed201ecdbb0079071e33482a704e63894320844b2519060e2d4860f0c0a19ac23f880282ab0ec453341398452218a093c66b1f39046e19b800c81cf0cdc0db40d79eda4f1465b80d68107254434840219e563d940108d61025a395a010cf651c7638fa003c04f060a1c640278021066e1b6436a86d7060a001c37b91eb059217b405c8869083e1494a014021809e0c140038603009e0c1400f80210ade1c5438c87411f9e477485e84a3009a039a010c04f060a001c37b811b058636c402783050e32001c08d82c30dee17b4027833725be008420f808324a22b8489b4021809e0cdc01084eb1326500a08dc01f009e0c1438a8719023616c40c1828a8237013c1828715000e181c00f811b08da12347ed92c722d5046e02783050e32007c16482bd0232039404182df09a213aca018519072a3b345508fc4803f013c1828719003e0b0c0278305000e1c5408d86030dee049c0268231147e0f0a093c6070f89046e02781cb060a001c00f85ed0c0e2cf426c40e788a20f0a04acea921e60fb48784083866e107c2be4021a296134200fc04f060a001c30386f70c060b2436f86dd05760af40e5801f0c4601dc03a8bf1017e0304073801b148e083c04a81511b4a4b7c59b86711ba619944e289c913ae274447489ce803f013c16482bd02320c1438a80070c0e007c0108cff0919007e0278154800f013c00386d902720cdc006841b017218944894007809e0c140038e8b000e030c02783350046046400a80750176020c0428305038e1c6479581271eca2b9444c889b06462272003c04f060a08ec2898743003e001c941811b1a2615bc561411b8a76144c00f804f060a001c94185ed1a1a4b7c08d844e8433422484583ed1d09001e02783050e32007c16185ed009e0c14289823b000e086429c93c5196e1c446c74219826604640aac1cb09b1001e00f85ed009e0c1428983cb0a72130c3fe84a507c6072c0aa8219251a001c19b8d0f09a1086620f833704310f2e00f85ed009e4b7c1e581cb083e0cdc0f2d0850fee3b1a00fc04f060a144c3a181e5003e4a0c0308d130ade23844c7401f89c6013c1828719009e072c0f2823b148e007c2bf8cfb094a1db22bfd3c50ed9007e0f28a47003e013c11d858319f612942bf4583a78a15fe08c8519866e134c28c9400889f0d0479541e589c6144c29d92df25920b2410986b31671007e0278513003e0b2420f833703ca0aa42c38ae1089d0aa6334862300ee0aa413b457d89a64c72227d0af1d92086c86c401f8476013c1828513003e113c94187190515113e00f804f066e107c5f8844e89a73cb409781231cbd113e02782198396161c3cc401f803e013c679401f8432039403082c903ca4b7c027844f2466134c2c78ae1003d0866027823b148e20bc19b841f12c64ffc16482bd03ca04640e592df12aa407485690d72266421496d821914a216fc8ba439382fe0e4c0be457b8ade177a072c62300ee0b2405f80e5187504ce00b81328ac30e1421945138476185a272c6230d0201da11dc04f060a183411d434192a22c4a11dc23b13d6123211dc3410476013c38e848d1e9611664a88fda8683013c182871904762fc4027830509ca16a432f834103fa1c544b482431aba0af408c8459001221e426c445988b2359c314434189ca197c2d4834103f205021a0c04f055e1394315823b17e20d0496f844e89cb08ec27281fd0cda4b249f78faa89cb08ec2e9823b009e2fc454282af25be0854227423b809e0c1430684e5009e0c1438a823a89cb013c1828719009e0c1430684e5040207e42a685ed009e144c1e5c3e5066e0f2a289c4e503f2058c28985a90cbe0502289c68b009e139410081f90a9a289419b85128a9b260426144e582c6013c18280f109ca183419b82af25a60f942a683cb89a2343ca0a940328020f2c08285251f9115363458337144a107c88390b1043e3b2a289c41f25be44e2272c693098d13667958bb91eca28840d99192895f3b8c0da81b317750fae34389a8865315c4194425d85260972123c1b91195001e0038dd307d6091a07ac9a3005e373c07a828c892f19b42d681f70ba90e4e0cb931a85831c041c9428d85820a32237c22922bd10c632a8ddb241d0fce3728a88874b2684416933087374a0c1df439385824be21bdc56f23de378a1b2c49d12790786372856703c10d7e0888dc4869b33ec1e184c2864f31a41cb8c9684ab095445c8ad483d3216494040a583d20292192cabb19d50c3666a856318d10ace93388f4811f375c484808e8543197450042918e4a11ba146c4a91ded0a0e043808304e5) (q (ReplayFast.packedGroup 6 0x3572052c343240201ca025c2b9047a1284299844900960edc1d583b1014a1cd436a89e30c06451c006846505ca221a052c04b0cda112429982b9094223e43ff85cf13f2142a025d1e1089214cc15c823d0e02128439f87390ada15bc47c8231014a0afc305804b069902962dc842500320292224c533229e1cf48f344238d4a12321afc63f1ed6190a11ec6630e4a1c0425082b9033e23dc21685b70b6a4ea411e868502220a34049898708461c946e885f30c8108f639284a111ee16d415c842d033e198c38093a9047a008c0888fbb06be14c41f0895301963744211c33905f508f639284a111ee0ae40cf86630e021124374808708461a9c11e4685a2e21ba233fcd25251d04d62d08134894f1bf425345cb9dba32c2267cf07099e3d62280c0fb0d0a4f1465b867e81f7128496e850101f6172a33fc67f12b9172e254802b002e172c6aa4685894235542808fb309fd1a062e98db08cff005c00d93270229172e8f585cb06991996311925b04ed0fc639c8a0710d10fbe593875107e20fbc86e464b8c3a18643428a968c73296c5248577149d08be117891d1d6108be7b4822e8c5330bc14b923e858b07f416245378a6614dc1da45dd8792177221dc723062a10ea2fbc31d170e25e22f4c1430fb1177e7429073043a41822bdcd090af5176e37287a88bab0a7427a40ed8c9203b228cc29303e614622dfc1fd0ff116c692493868b5b148c69043478dca0d1a22fd30d08bd16ae33589c2854315bc493406f80de0a82274c55d09d1096618d82588b2314ac998458f859a04222c4c55b1a65061647e818486b700941ad450b87621e0a208c723111108b6208822c868f192c1a3415f8ab6057a1b0c65306c113d6329869a89d3193493442598caa0962137c2b904dd13963fa9322889316bc22444cb809a2cea258c04d15dd125629084f5072e3faa238c74313d2344c003840c88bf1c947f692b2855317b415444598ca61d7c404883f11de0e442cf880c88af4bdc40f818e886f1c2443a887b0f621d7c42d81cd10bd109e46f819888431c64755440f972e043458c43ff8b461dd21e6c43d09dd0e769d4800086e30c149884067875a15b4298934f05e217e470f8eef1dfa48b4033436f9c7a07bc75743579ff64ebc1b342cf820a06cc84742a5809e4c82151c5ab0ba909f60558c30849f103c759424589e244820aeca5d02ba240a119cc0119aa06e453641c987ae1bf428282a50dae1b6c27341998412000a0c7c49d124106065af8b5b0ce62d720bac8a7216d05c69c68ebe824b237c00140f98bda1392079c6570a1503b6339829d1089036608b80fd098503469c4877e819f3fc4747812520b1030e3618b3e8127030c0d18421005d01de31c922080a711b41fe8a628067186c30c86b30b1d000e06c8e970b12104c03b905d0b0601dc82e80031e72036474b803301a203b46e381590826014c22c8495091a1174236846b08e210f42b890c92196024c1b887650fc6109c30f88952442132c21b405382b2000c79c80d91d2e00cc068805300f601dc82e8695019e1acc86890bf04fe03cc04887650ed61eec151833f255239d40c08835219d03ce1208245049e42e46dd909081b308cc7cf90cd23f6431c03b905d01da048c2588ff5233242f406c873d0ae205c481e80f32196105c5a640f3a19a000c79c843f186a33442a58b67219e469c38d40d980ee417486681231fea4664001817d01f2017a001c07720ba371c0cc816f02ea3e7c0e4843d013a112c22b84532196431c1b780031d2e010c8d283e907fe433416790c90246117c1ce8ff50fca4efc3f48d7b132a0f32001c1c90896432c22b843d00ee41740cc816f207a3e7c079817502b2371c090812f1fea4334728818f09d20d5c6a290cf218a42fc230854b04fa036400141c980ee41740cc81751b8e0724357848c83933e7c3118e97025e104c866419980ee4174076819903911626866812f1f3d06663118e9700ee41740cc85891fe9063e0c790cf09d313a42c34583809e072a20acce5192501de2c18e971f3e04b4866841501da01da2c7c5d312e103b607480ed20ba3a5c2c1c12b1f3d15fe3728651110915f630688068a730a5c0f9902c8a3322a47bd4513852e064a27dc60b009d11fe2e181ef1f790ebe39284fb15ae1b6436a86cd0dae19b423f83af045a114c13b8447131913ee36a81ff049a19b40fe827508a6361a06ac0d50c4109366c2824d099607f4732424d8c1a093226cca4523ed132e2658611009d132e050824d0cda07f460488cd0baa0ebc0278fc68913183c027435f89420d7ca0544818f26013a23fc5d50e6e1b8223ad42900ed119e88d911509964462228c4fb09fa12a43b8444f8bd22192210c6db0dba040a0e9c1b522e507169a981d2819b1ac40e280cc87db013c19b43e3809e03221e9c655241d0f2e0fe80aa876b0bfc00343a78f421eca1c3c6df0da21e1a00ac01515550dae42e9096866b013c18240e58bda03920f8ca5303e206d45f6408f825a04c4723403f811e051c37f803e809701340258faa82b715bc8ee90bd094a263a01fc03f011e051c2b785bb0e0a4ea49908ac30e0a023c0a393a9264207bc15c8d09007e07d42bd819f13020e248ee8507066a1b842cf815a866b15bc8a3800d1d220ce20c8c69f2395051e00080c8807f00fc36d859f0daa) (ReplayFast.packedGroup 6 0x2ae437783910e120c0443d8aed0ebe00fc578829d0d3504a609180610002019c04e8563025229cc537838c82531bbc01c8ac10ac6195c2b783910a521c24045c87510fa20144198445265e022c708412380c204245698039028e042403380011a12044c2b785bb0e0a011c04e820a82271294251806303b200ba07bc03f0e91019e084806718a604240338c81013a154494385bb0cae16b4451406780ce1d6c04e8109180e019c1ca818d0d8a147c3868875107617140f780f710fe1f849438d210f92191c084806115a62ccc8278b8480cf03dc04e810900ce300c596811321762dfa089c52902122cb48a8887f0fc2051c61c8113187a048c5bf41139e9e2be45bf406780ce02742dd88a280cf03dc9438067071903de943809d0212051c00080610e0a2f7c07b8113178a2a8c58f8bb70cae0a2433186ef06021c1c5ec887510f6201422c844112622f72089c10900021d6c5e940f7813a00043828bdf250e04245e48a751902195c690409d81ee04a404e810900022f4c000811317c10276000809d01ee042401c8705178e0dc45f1875b17a904a6094803881ef00e407b812980021c141b84123862a24fa089c6ed050a143469840f7813a019c94381090dc63b84384887525ee048c15980f70e464d5c5998c41188a258424d85bc81ef04245c2406782120c541258066813b027407b811302d604a418a824a82531bbc94381238cae048c9318ece82474a1c32b839702d1044e89f803881ef00e489f809d0002044c5f9409d800204245e98039227e042404e8b3318ba420c43991d91f322e1204ec6090212037c04e928702120e3c4738b32813b0424033c31517090186030810927521c140918061021203dc32c8241013a21d441d8066824701840848659048207cc9d485c117ce2302030c65904821e4407b80610712027443a883b113d0276386850723be4532030c5bb01ee15bc1208ac300c1019e2b785bb264207bc2fc805f0b9202741c490bd00ce3f5208ac305081903de08a93a926aa03da08ac001021203dc18d8bf300022f4c089c75b17c103de9438659063103d61e681ef01ea195c08980f7063e11a207bc0f514b60f340f786570ac603da089c0f513b6195c1e681ef0ad603de2e088c081eb2bf41e681ef198a2fdc53081b901ed01768768e6d1fde017407a8bf514be26fc57d80f78526203c95181a481eb2c3473690ed0be21b94445883f258204d467580f517822864094860917f903d673685f10dca1ccc3f08233101d01767f785f100ba31645e88ad10dca424a066c74714e20332074cfaf200e048475540dd8b224a147eb40d3a52a4dba039c087011203146f9405d946a2f440dc8c50808f0054049800f060a072c069804700ba41ec03980dd20ee0c140e58d0d23f6045456f40dd9e4a10fc68681511156316c01c8a3480e70c149be405d802a024c007805d01a6072c1828073094245e42628b4d01d2145c84d4073801e072c04984ed162e03a456f405d812612846aa807301ba13f4236805c81bb024c6aa93c5002a343408a405d89fa017427f4073801e005403981a7033a0c140698f8f20fa048c7f14073812612842c6847900e620c430c4073802a024c6aa93c51a35011e00a8305001e024c00a854903964fbc069909b0a2e038c58b400f812627a400a83350ade1284049800f02fa028402391dd06f6378c039834301b9011e2508de3001e15bc0be80a1012647741bd807313d200541828ed9028a0d0c02384651abe39cc16340dd80961232039c8db00e603740bf400f8126013c00a809301ea03dc00a80c90ade47841828337241a37fc023800f0cde02841c992431189011e2b791e1012627848d9400f802a15bc8f083050942378c04983c308ca439c0238393001e25c207bc56f23c20c140a98e2901ee0d040bf40f782de010c56f40f58ade47842508de30126078c3a4880701ea03dc00d837708460bda07bc4a11bc6024c0ec83c281eb35bc6c240d3846600e452840bb999208245a8409388122dba031c02d0cc616dc11a835e802b128438082b9002a14c403186d523d5018e757823d05720afc00a8b6f0e0212840ef853115320b44088804d074646bc48b81130b19012e3a38d12802b0afc00a804b0c31005675781fb0572005447c8701012602ec031811105f619bc2b682c106a6008c99a8b4681770054049866f0ada128415c8d8d0e023abc0ef900d235e02ec68182828127128415c80151b1a0afc1e184c5047a005415c84a11b1a0afc1e180d280c7005415c88f900c615b416382e9092217d2031c4a1098a00543808eaf0942077c15f90e7009e0ae447c8d8d0786463c75784a121ce012c15c82c70e920ba42fa809321a5005675782bf009608f42508739002a018c07b84c480c73abc25087390bda0d0c03182e3279a1312031ceaf09421ce400a823d0572012c15f8063005617b401686d50e6e1c042ff9367047e09cc2628d351b920edc8fe4063894203d403180f78daa1c0406080f706860f6c17182e908690f6e2ff86890c3903d639c8e9480c71c049b78dbf259e3eec8fe85ed076d005639c84a107b60f74262936f0e6e03d400a828300c60d0a07ac4a11d5e1ce487382bf078608f48dd86d503ea2fc493580a101e911968848de2889316cc6a14425876e0ddc8d443b78686486c00642bf8572))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0f788d700fa01ec03f83170626096c15b865b11f61214471406b924601dc0028001133a00141e588d710ea1ec432a809b03de01aa04dc005000202ac4ce4077a752248a035c07b00fe095a021ce3d1ae21eaa002c915000a22cc4c88043137601f403d878d24062412021c123124500ee3728f26800b26ec0918004801725442b04005a4062454002800b12460cdc08d807d010201ec03f831511ae2414191830f20a63d543e581730f6a214412c89b30e86223427b899d0f5626b2005c005001600ec6dd87f88077245446b8923161e01f44828323061e1f243ed8c148017002c4c3807d00fe248c48a803b066e24141919046807701f403f82ff2089002e4c8807f0076010c005807b1e9205bc83581bf1245010e01d80050086269404d807d010201ec03f8991161e248c46b89150e460c443e587cd0f921ed442887db04b226cc7a789ad0c9e18bc1a486b70b261cca021c03b0016010c03d807f015a4cd47a0807700d502b648a8723000a235c4918b0f00fa01ec03f817323c24e94943895901361b9c18887cb0f9a1ed439982590c8e0f1c4d9407785fe3cfa021c5d70076002c03d807f277626444b7807700863d0a03bc92302de026c03b807f037e419204dd20300d501de90183368087135c64d8f00807700ec021406b92462454191890480870014910403b8076001403b891f001601ec021806b0c0e26940a883fd1ae501ae002809b1e6d00ee002800b007601ac04dc0051322079c7bf89b30c222c3c4c1899d0ab20372035ce190c764bb46c986e10df2054a01dc633000a3cdc309874325da45ac686400b800a002c03b80050016488403e807b0076010c78f403b801618cc002891f00fa01ec01d80431e1201ac78e8595132101ae03e807b0e323c4a021c46b1aea112c0718613091d00ee035800500fa01ec01d87430c0e184c98a89a51ae63c3479085d91e3100ee2358d751fb6182c0a2400b9baa002c01d8d75089611ac32e8a32807737540028148801737543508d74800b026c021803b1e3601ec040807f1e8a00147aa8b9b1a510016040803b00f6010c0058f5f02023c6c90a8f05017e3d7469c8d3b000a02dc05980b500fa054c26489e9124624544c18947224625640a38323062a12740878fe91f060caa005c1010136010c01d8f1b242a02fc040807b266a3d5409486f9001613f42828535095202b2005c4c9010201ec78d92151e0a002c348861307c200ac056cd0d23ed002e05680b7010201ec2eb85fb00163cea094c04300f6020401d8f1b242a3c1405f8f5d12de135c2668f571eb6179c03d80811b86100c5158e368203010c040807b007634f494189b3049a02fc7ae8d3b02a627a4491891513062674943831501bb04b42bf409b808600ec78d80bf010201ec7ae807f1e8a01e406591f7005208fc331809b049a266c205813313d2054a04dc07b010201fc7a28f1b019647dc014823f0202364c90a8f051eba34f404d847b0c6e3d5c37084d70df225ba04dcf1b242a020403d8f5d1a820d1431e8153133a26948ce85351322248c4a380dd126900ee05f804300f600ec065847708e60ce409581650252364c70c8725085e18ec370809b0df61bdc0b489a4807700ec095c07b008601fc05f8f491baa34b469781531322248c48a898301360c542ac812d049a4a0c4ce857f136500ee05f804300f600ec09586f90df61bdc4d293bb02d322ec0a98150825704ac19c81651b26386409487251dc90596021807d00f63c5449189150646241417f8f12825700ec0218a450e4a04ac2b8817d0086065c7a5412b817e010c03d93470a0625342b0812b242a026c4b78153099e264449c81471056165a095c0bf008601f403d8f1f151e3c5c095815392de26442bb8982825701f403d89e90352356c7e58f150776107a05fc043234e04ac05f80cb034606740d38f1b21ca05ec2c38ef50a6a2d32095c0431b46469c040807b1a7a3c6c8fb8d931f1600a4370858d00f6020403f8f4508fa11e440d89a50b02084479d404382563dfc021806b0e86344c94380a1122a248c4a38959028e0c5437388850cae15f44ce4147930604b6955881d00fa020403f8555122a248c364930e8087010c3a1812b9322028403e808100f6251c09589e91366260c4ac8d1110461e2a095c07d010201ec4d9898312de34444118a4a8137485428186f91ce614142b080cb1c31010e0b781730136028403c81e3028e3a1c3a0826d04ce04b402187f913560b2416583830da605941da4043810201fc833808100fe3eb4021812b1d4d04b6133808100fe04b429a8c9b1aea3eb4833811f200504b61338d75010201fc7d69067025a43d20a8cf3d1ec217647ac414780d64dc411f93a4828b269403e807b00fe3c3c78d891f0d1a3c3479085d907fa3c62094d00909b1048e4dd830309f6480c10a89a50332241207bc02300562b3c2fc408b8cd61c9440390b480cf243c039403f8b761c140008039028e042404e80670ade048c32b803f008e342408982630712426c07b85630a52022c38640f78b7602743828001028e00fc03380390212011c684811304c6048c32b83890602198c8c28ba70e1221d443f883b0f921f842e481ef01ee2fb48278b4e81ef1c140008147007e019c01c856f01ee078a01fc1230cae0184000803900ce02740948aa714fa) (q (ReplayFast.packedGroup 6 0x12499040ef809e006458b84550f2e028e1ad8179014501c62eb83c9059a1c9448985b126de01c43b982e50f5a151c13d9335083a062c3d7874d03a2075c34792250ef5038e271846d01c603bc091828f26dd048e0918d4319ee0ae40278b9b27d613cc02941238bde350a05acf351a8633dc2718343016a013c82b40b58572356405a82f48237198c3928e311465039664b8cd514da057c5d940bf97ee4afc5f040afa04610a204ec1b9015d016e10480dc8003027465f92030002027465f805b0c163072000cb4b197200045f4809d197e016c60e8b9f06460c547cc87c10fba4c1c3098cbc813b016c60e809d0dd632e405f8ae900c2181465a40bf813a1bbc5a58c9d00b630741e58093023632d204ec05b183a02fc0f780ab196a3abc04e40bf80b630744c280bf196a018404e8ae90e120ae443a883b1c7a32ec39280e5197a19446dc91631972167c37f86e10202043c08dcc7502564ea45f4410f833e2602080c1f5041a08d40f640e5996a016c60e848500b6307462486090cae426465c40bf80b6307408083cb15d219546b5405b81ca32d402d8cbf017e018457440bf81ca016c1f4804f17d2046c5a582b9197e02fc386887d0f0221ec3d1806d021e293c0d98a11026e0c84083932103de088c10293eb0c31043e02d811b16960fa40278be9021e31d400a82b9033e26142b782c903ea15047ff411b81ca32d402d8cbf017e1c3443a883b07d20b34377858f0072312432b893318ea0cd40b040e580b632fc05f870d10f61e8c1f4806d0156013c1e581ef17d2317c574405b81ca180c05f83e9196a1b9408d8cbd0ca22bcc5f4805b18ea048c1da853713d2293c5f381cb277232cc18e8dab1b2d048e0368af317d2046c65e829d017e0fa45058fc70251046e30380e580da32e4072811b07d2480c5a58209196a168405f8cbd18aa3124328804f17d20a7428c82251ef22ba43d181ef1f7a1f7c4bc8a4e8237046c57480e5196a32e405f83e924062d2c104804f17d20494154805b000e31d437c8719094221a49cd8ea08237039465a8cb907d207cc7bd88430f4a089c149812281cb0fa402780e481db05c46b98d4081cb183465e806d197202fc1f48be9053a046c5a5820901da089465d87a30c561f7c0cc89790e32293c0728ea0823718342df811a825310847584123809e2fa205fc52b1965016e0958c1d025207bc05f81f315d232cc28e8123074a016c624412b817e184c08741298252043e0878cbe825302fc25685bb025a30741ca812b0252293c60e806d0e32282c1a1839b1d6904b630980be825702fc1ca81290256204c41f85c50b42181c65c412b8a0e0e5425b41298e86181c8f38cb91696168410485c510861e9403682228247043c65f80bf03de293c18e833f0ff22d2c3038cb9173e1bcc10482b706464ee43dc410f9966147c386887d1066283a05fccbd017e32fc3288527249502fe0878cbd0ca20cfc091872b0d8232cc0948a4f037e02fc4958ae90fb620ec23f412999660cfc0ac81b9039604146a34123895a4a1c0918315173d048e6598cbd053a176c3ed91ce823702fc574410f997a0a7462483970ca2043c0f78784821f32f414e8c470ca21b943fc8b4b27c22e7a05fcbe904820abc65e8cb30caa0c6c14981bf239e1f6c05f810f17ce072c6cc8d9b2431043e17f8b4b06360a4c65991cf0fb620ec0df8655021e31d494386e708762e7a087c5370ade131c7e79297071207bc2e48cb4817f37ac6f4906d10aa072c206928680030b340008cbf09f602dc1048cb88003013c1668001196a0f2c0558ae903de02fc06e81018c1e32f206ec297262e40aa05fc2cd000232d402782090c0a32e205bc30309f6049205ac4f30bf902ce0d7861a815b06fc640409b81260c2c049858702b2026c0e5809b0286414404982fd1ff620847ee409b828640cc0da8cd480ff1a640aa807f12e6234445680e112fe250c1f5890c80ff0ec4121820103f2104c2a6407d8b4a19cc6e0407b8ca603c41c488d907a2381a03cc317086101ae18d813480870b2485b8944800b01ac021800500fa21d403f87090dd626942d786ed0e4a01e44b787c7015501ae04d800500fa21d403587090d7601ec2f2899c8137235c002807d10ea01fc38486ed0e1a25bc00a809a81030c14001407f800a01f443a902b120901f604080ad122a1f2400283cb133a20ec035807d00fe0c5418986c7056a1afc164819f000a01e40f781f50b8a0a544c083891c3e251a056c0ad0f6201ac002807b00fe02ac0f780b326ca22f2059c7b100d601ec03f831504a6235a040c959010201f440f878b130502b64ce87b100d601ec45088d68087010c4d64077871215ea021c0ad00ee001402181ef09dd02b603b8005135a1eac4279303107a1c344798507229a0e244f2809b8a4e256203bc9ad000a020403d8077109e214c981880b0e121c344ce86eb229a269404d89470c0226cc68889908137141c002860505c224d4291895880ef0014035808100f601fc03b8649133a18bc35d870910ea1ec412c83cb11ad01de4d98077134a18044ce4077800a01ac040807f0dd61694384862f133a21d4327864d0f1e235c4a38991049a1fbc459406b92464ea4482806b000a3e5c4c8406b924601ac03b8005275200044ce407790ea4ea400283cb0f921ec448a8005009e) (ReplayFast.packedGroup 6 0x1c32026c2090bae1b6436986df2736000c15a86f3009e0af41da841f05b21f0c38c88490bba4b72002c00500b100be0028776805300143bc4027800a4d4200bc00524b1002e02680270796005c61380230016453460c86ed057230b498585c6804f005c0118c1923d2013c026915510fe1f84005914d0dda0bfc8fc85410052309c05585ed0ba208e4434802700a212bc0e58ac1101e41a48078b62804f4ffc55f874919ea3b3a011c00b002e30b475781ef002e008c613800b23d20bfc0278e3d107e21ec618802f0e1a00549704023a3d20bfc00b827d0046169c3008017009e17b40fe82af0c521eb449b87c68047005c8f482ff0c3230c405583cb009e005c8f482ff0c36186402884af0396002c9ff82b90bda1734618862111f21f1c37192871236230c49792191259002e00b91e905fe013c0058eaf0bda008c60c80270c3618640fe81f900a201a48208541039612bc2ef4027804647a475785ed00161c9400b82ff0572013c37f85af0dc2009c30e81fd0fe60abc314803d0a7e08bc1c282ed0955009e2d783ce80473abc39291e905fe0ae401186190c9616bc04381dd1b9e07ec11b40238e4a0ae410081f90b9a03846e7400b857247a417f800b0592113c0ed8023010e247c6e881fb0979002e8f482ff1d5e113c005891f00473dd4325400ba3d23abc92981db089e0ba4175872505fe0ae402781fd03f6198c30c85ef0bc619141a2816d0046472429f80210396009c0054053809e2f0a026d203002e30c2021c6510dca0a742fb402f958230b42d18463178500a60308ac0804f15ec021402583e6338a00bd1e905fe009400b86d70e7204ac01291e905fe005c39c84e509c621a200bd1e905fe009401380170e9e35549914017804e013c00b81cb277200a200bc005004e47a417f8025217a4c8c0278017005e17b402683410052123402886190dfe175c35486a11a1a0b3479593c105ca0ba426883ef0bfe061c02b82871fce16bc08b923d0bf219fc04a848f0cfa11743cd92cb26fe49ec0dd832e809b013c2b886af0c3a174485a402f80a647a2014c025002e138c10c4027a3d20bfc0128017057215042a1801511f20b242a085430a0e17b4751804f04d6072c686826b21da41c40f7804f0b9a186402e9235085a1b8c07a870d048a05744f98d4c804b3c4415c8017004a009c16486ff005e0bfc17282e900461b541ed93cc804700bc17f861d009a1bfc15c82310d02035c01480230ada1a7c6d4820300e23ffa017c04d0dfe2fc415c834304621a0417c80f71b52008c0174071802a1502024d2ad059100a60268174804f3c4407f40259d5e47a417f80250dfe0ac2012d1e905fe0ac40268bf10572174c0128133077e09a4258845324d500962e991e9002e2fc401381f5004a367c22393c4804f013417f82b9009e0bc4101920b256e0bec2d9856d0c3a17fc351819124620a3c9b88b9b014500968f485d300462fc415c804f03ea00949e28d8f0e720034935922d173647c482f8d6502f1009615c810f05fe00542a08cfa804701340278025011204fc7b68203001a15b4337918f05061ad4511401780ea00a40138bf106ea3cd415c804f00e2005c011813f1b1e0b22011c02706ea013c15c8f35005201d402480230169012600b837517e201c479a82b9009e166c0268048802f0dd467b83751e6a0ae40278017004747c41ee8a38802f0dd45f88071264a005c01182b907c2169c099801501de2382038cf350572013c39283430b620bec8f883e107be13240384075804e0dd479a82b9009e01d4052811101fa02c448486e123e20032052cbf106ea3cd406984f311ee13b4392842480eb1b5436d802706ea3cd415c804f00ea02c496880d323e217f42d3801725fe04cc1a682ff0a8101d6013802902223bcc36a83751e6a0ae402780c500e900a60138375089200a45f883751e6a0ae405280c101a613cc27684250dc1034e05880cb022d03060528029004a00641ba8f350572013c06080d307820f144c58d2b05fe14fc27091bb001a26343d683af0355034e0148375097246ec37082c706b616c4006926b245a2e6c8f88a7b01a60712060c04f004203042c1856f23be130405892d123e20e1a060c029004a00641ba83c513161fe41ba8025005200641e2898b05490296014802500320dd479a82b9009e1c9437480a507c20f7c216810109c213cc1e2838717e218043018b1501561e5c1568ab11cb6478a052c0250182032c23983731a6e198465b40759b1e01263fc9320804f0ae4024802d004e00ac00d837d06fe0e0403a800d024501d6024838106fe006c0158027005a0ae4027807501c60294091cdcf14ee0f92071c02705720b9c1728d510a8e2e6c8f884d51aca047c31040b587c24dbc0714049816a013c2368cf71a86138c26480710092038e15c91b10bde13cc9f5405385fe0a92024c0490342013c19c4049816a038c024804f19ee014c146879720b5014e02980b501c611b4027813f05ca350c2718cf7099201c415c8b69168e1384091412b898a150a091c2e50041014e02780b501c60ae4236804919ee014c0918b6906720b942718d0d05fe3a7c54d412385920b4c0bb85711625014e00b922c809333dc024846d009e350c27184c900e20ae491684a900a503be27385a70405012617f804f19ee03bc09f828d005e))) (q (ReplayFast.packedGroup 6 0x191c3c48af70e4a42d202cc10700c2276c08380590b7603d409c8039004621fc3f0887d10660184559811f8e0a04b408b8add15b6091a083c0610f2a055c2dd803f020e2c3c15c815b00c216ec371811e82b715bc56182c882af121409c411f8eaa095442a410790ea008c01f40db80464b3206ac1170271025e32b884c80334a1c767400d801a1cdc00c82770c46003439b801904e24d343a587ac80331cdc00680970e4a03547d5808d003240d206ac0a10c460b54311872501b6188406a921509aa047c2a340d580021c941f3886a811b1ce439b87251f564dc40bd400d801a005e39c80110c4605fa006c343002e0034046873906b24b62046c7252256430200bc7390e4a090419f835102fe0d3c920829b01aa028413287ad011a49543a692a11ea621c408386952182005c2308800820f1c9417e8c2a81b7485c3b3401f8016007a014d0bd1f9e47740ad828b25e63f4a013c4c90246041c5ac899918b61bbc296870710ea21ec43e92f7103e1d7c4198a4d09ea4e5499783f90cea19dc2ba818901b6245c0138029190e491c412858512d61f548de41078c921c7c875810715fa0c5c35541078c3e2d6415b86ef133e316c06481230c921c7c0498c870c4e147c383887510f621f440f875f106629349ca806507f215d40fa81fb0392000408391bd060e379a0aac0010576388a088c111035a36120a9c8610d350446000811106d6335464b855908ae20b446541118142045c0888ff882a329b40008c0119aa08cc5d981430fb22d8400581171f6a325a0a4c1f52591051e0008bb314da013c08b8c971f6a33520a2c117250d04fe0aa81398016027209bc13919aa04dc08b802310ea4bdc6408ca502ae296a09cd203026f04e419b81cb0c6204da09cc117066e32040e586390c6204147e08f9125a6023a09bd3b9210d04ce1828233039641fa08bc3ad0ada104c26340ed804621ec3d1870505b6105414e8226813b048c0558201013a013c382804d022e18ac2e98a670266180409b86a10d664b8c18281cb00062d0c28b81f1043a03b209bcd7326ed04ce2468123030a04cc1e5809d0156080425f82c682671c1419a412d98a64aec5694123807e034a08ac1e90099034e08b804f02460454069856f001e3e8c77085070e1221d43e48b59025a06b47c28ba8825b05e409d8e05175104ae36f810e822b013c069804f0e0a045408b4123809e2fda069c0d316b1045e382804f009a14bc1828a0b00da150c75d4111801e150207fc60d091903f6295804c81f316a432f8dbb06bd03de9488026800f002c00340ef872a0132073c1f318bd038e27789571461035e0b38c5b1c7a318a069c2cd00722fdc166803914c22db437784eb03663412060c0f518b502d60de859c80eb01fc005406ba0c62c92029cc7700c24eb2028c75510a90136005804f17860134028860700a601d461386e5165630bc14e865127c22df2029c053067e155c943908d00d501d6026860300a1014e611804d00a2289c0298603184d014e0dc80530aca4ffc01d8075185d00ee49587e1007501d6303805080d701444f48a07076a4db4073404d809a30a2029c31d00a50136005804f016a309c03585d716560824069833700ea013205ac04f00a218345be8c2f17860a7418a80c080eb002c7b88075024a03e46798e991f4204bc86b404d8016014405a804d0591034e005841e80d70144035860d185e014c560829906362df4060c811016b002c595406b816a309c02993ff00d62b0205ac7310bae013c0058bc31656082405a8ac1052620445be40b58016013c2ab807500a204941da80f9016a1d0438b92871846477c61240b588be107c05c407580ea014439b873f1d0e30bc02780b5053a2f0a05ac0750cda014439b873f1d0e30bc61386e50cde191c0298b7d062a02d203ac0d70cba1cfc39b805124ea034c0278c270dca47e432393ff00ea107c19b80ef1116038c41f80f7018203f41498ab527e62af207eca9f176a362c5df40f780a201d439f8737009e478423883b5095e072c83a40ef80a201d450e8471250d038e0698c270dca013c8fc864727fe45d43998a9f177e1edc5b140d781a6013c61386e523f2191c02893ff185e0abc314800b083e0cdc24690f90cc2035c9439175153e2efc2898b6281af0ed438c8e0e81a71cfc39b805122ae19ac24640c1956e0a4c5f040b5a7fe301c37a8c2280a301440278bc3062a2df204ec04f00160322028c00b18620f8c0288c310016228a040c3d3039a218a028cc31009e002c1e580ab03de014454f8b1d0dde02046178837205619c443a8f750f6204e2040c00b009e014458e86010c562ef4104808080a330c405581ef0796002c05a8c2f00a2180404e8ac0816b02ac0f783cb00162b0459586ef086d022604380891a2d02c62c4913118dd0296390855f10a9028e7d38598813b468c14980a52106028c43f89ed013a2d52052cc2919962994294903e8147493c43b9082812b2544184403383fa183c005860d09120c143368601042a0254116860f0c1a180401980958c1a122444740758c26002a02bc7570cb6015a038c02310ea1b8c1c7885480471c34011914c80bb0ae4080810e80af1954633402380ae0054034807100460172038c52d0e1901a638687090dd614b466540238c0a008a02eccc500b3018457a405790ba) (q (ReplayFast.packedGroup 6 0x33845ac8c5b006a40aa01fc09f0012004c4dc8ca90e12146c0444013857200fc04f8013013a028c0048c9f0193002462d8afd1b5e3382060c00906c6008c43a86e30716215205ec0090181028e3048138813b04e408b9287000a00fc00985af0dfe1c943708499004621d440f809f0012000446a82bb0a9e106c34e405d95fa0f4c670403f800a004c011809f001200fc02e9063011321f4419800905760fdc662405d9c6616bc37f872500ba1b8201fc0050026027c71986630b5e1bfc39286e10932008c43e883310ea207c004870500ba4ea4943906300020aec2a7841b1bae42d46628bf726ba2982009c0050b5e1bfc39286e10026022401f8101033e373a01fc013007e0014330802310fe1f8404f872500121c1409c93a90c1242d45fb8ce10b8225f45304013800a16bc3928ea5013e002400981390c1200fc6438c5b15fa2de4670403f813e01c2009c0050b5e1c9471980631b9e07ec27740058026001401f809d01560ec401c81f9030a26048f2403f800a00fc04fc605027100fe0099287216602f4051809f007e2bfc06440a3817a004c00283cb234600fc0688b0701462c2a068d0b323464a1c0688baf062e2c1476740d1a3464a1c32780a3136a0c5c5d840bd8026001405e860f013903268ff89b4817b42cc94386e300d221d405e8855079612d205ec3cb1599028e051845a80274ea400280ab0ba2032400283cb0026155c05e9169161e034205ec557079604e4064802310ea1b8c2b8848501ad004e00283cb0272032401188750dc602f40098117090a4a1c06bd0b30b822c1442a4013817a001405581f900720f2c09c80130b820f2c064916901a3008c43a86e321662152009c93b002502f605e8005027e0f2c2be92872166032401188750dc62b345878854817b0324002813f015607bc09c8705090e496c24290b5006e03b42098868814719cc41b409f87960012046c117013900160028087810e00246628a61036a14b4386887d106600246628139022e4cbc62d40878012011e6628c8714c2009e28f870d001f21f441981d2800b0024023808719ba33840468ba900122d648158875103e331409c83e9000200146438117001e316c0aa8ca8800b15640048b59205621d4030851f00122d64377902b10e6476410382b710fa20cc40c887b0ebe2ca462d802709ea29349ca8ca9053e042c08680d1000a3622046d3a90119021e0048ba900122bf418b8af702720024890808726ae0514875408d808e023409c8117001233745fb8ce118ee2a4a046c0470192008c43d875f0012316c5fb85d519c1011e09c8485008e00240328ba9019202340048bf7004621d400491210dc60c548cf8854811b0024875407180123312023c009198a011c03893a90002008c43a881f25ee20ec0f7800922421b8c2ac8087011a027c5d48c87062a063c06b8854813f00245fb408d9a12101a043c0090a0e45348ef8c7680e30324000804b00122d6466e8ba9190e0adc24e88bf0c12335a023c13900e2011c09c8009224202349a78086811b011c09c8009224201dc043d2870d56002440b8ba880ef17e42b781170edd011e09c8009004621d403b93a9022e3334023407780ee008c43a800922421b8c94388552752333203bc13900e3121451d405f8012331402cc009037e203c57e4047801244843718a3b21d6215201fc4850139004e94383b1002500e610080aa801301640048071008e1b6c36f84a309de00e433181f5010e0d7a01cc39d007e008c43a883b0012017c27781ef1c7a4c0c00080390dc6285405e405f80ee07bc02f4077807200fc011807100b221d441d865700ee1722023c03f00e200e432b802310ea20ec09c80472752002427781ef0b86167c6c082b9221a1ce42ab86e111821bfc1bc40478ade44349a74039873a011c3288009011a00e427789f3004607bc43a88c11076027c0714087810e043a04fc0590cc61c9402386510012023427781ef13e623042ab86950e821c143a4408d807e0ae4038856f00b2011c34a80090e0a0234631874903c50236011915d10e9011e023807100120164046809f17a6012e006804a813f011c004839d179d023601c800904a2011e19f800900e216ec3828059008e311462981bf12da0002038c03f00be008c43a883b03de4ea443e8833001201c404b8bd30a4e4a1c9848c5280e34ea45f0936b004621d402f81ef09e2002462083f31901017e27780098272121400480590212008c43a883b057204e408b8071013e017c9d486e3250e023202fc02b0ae2028402f409fa61638f2038c0710212008c43a883b06dd023650a90b3260621d42dd80a310dd01c6382800900b204e4084809f011a121409c8117250e42cc01188750b764ea450a80710147176c774408d86d20bf415c819f0142028c4758eeb238603d4046926b148a4c6a07ac66f090a42d2051c0a10ae20e4c91e88c4813f01640118875107619bc4fc81ef1c7a26ba004c139090a16ec382861500b2042405181fb2752027c7e380088147016408482b90cde01cc37f85af0e4a1b8408084bd27521c9402c866f0e0a42d409c8587022e4a1c0008721077214f409b8443277240141aa80a280c3156428f845680b30e740308059161e16ec38286e302721e5457a803f004621d443e887f07e620cc3f08ab315a6045c9438855023e) (ReplayFast.packedGroup 6 0x1fa051c55b031d026e09e83be80ef013c03b934e8103002c02f406f84363972025c0390aca008a018c04f013d00b602782a70e8e182404e848b006201bc0658dd1066602d402580930002161c040835701864e7c706809b005a028c90e40c39a5200fc04dc09b004502d606480c3016a0102061c43d0186007433d85730193122c018806f0196243c15387470cd229c40e186651a3e0324132814a81930b24010853d07f606a2037c90f22f500c624280c3003a00c406582a709161d1c334922b0d42046a018c48b0186007433d890f0cd200c403781c70c8216d42b884830865030e242861f054e19a424580c32456052411f40c3891200142d1804b000200d401c8495008100160028ce28183001408840bd800a054205ac005028d02ce0028aae816300140994075800a01d2012c005004902ae00280e48137001404d407f800a01fa054c0050b95028e002840e813f0014119409d800a33aa048c005064902360028326811700141864089800a2dd2043c00514050206002830a80e700142f04071800a18d2035c00505dd01a60028e6c80cf00145584065800a3bb2030c005108d017e002920c80bb00144cb405b800a475202cc0051379015e00289b680a700146284051800a3002023c00519e101060028c68807f00145d9403d800a32c201cc00519a900d60028c96805b001458c4023800a29b200ec00519dd00660028389072e338c0fe8605092e23340594013800a2d82007c0051619002633583a90545001600c83cb001201c40028c870a3e4a1c0098cd7210621f441980230026007438287470c290016004899f0272003c00c8005022e044c0ea401d8012331400e800f003200143318725042e4a1c004801319ae321c841851f10fa20cc00480238eba167200ec00f003200143318725042e4a1c71880130012019c0328c7701b621f4419801d2752124c02a833d1aa611ac320825f06ce06b4020401d800a0064331800f0e4a38c4032813909060a9c033917b019a052c13286a11465006600c8035001200b41c58023001e004c002872519ae33845ac8ba90cba42ec18b8bf721061d1c1948875042e00e200cc035001200b41c580230246004c8d1800f0caa00740f7934f17520c5c00c4035805a002457e401d852e00b401180130012335c00e8b58805b008c0078013000a1c14070802d100e02ac0f7803d083600d42b8808d08721fec034800110ea207c546835d02f204ec3c580c315ba325406e8b3e806b003c09f803f006a1c140078807015607bc0118add00260c5c5888b8f00b62e2a01fc035002601a443d875f007e0c5c02383611709011e00783170e0a201c5d8403f8e0a003c4038b0b001e00149438705002601a443e883310e6476443d875f10ea2014055803d0836008c8d1815915a62bd45818a9d150e234c56d84df272a34445268cd9040e0e6405a8195012219e407b4035801e00149438705100e004c034887b0ebe21d43d880ab03de008c01a80810f2a015c4da40358e0a003c40380130046468c02b85eb1d9d00b6002800f0e0a022c011800f0afa004c8d1813f250e0e3c02b8b0f1d9d008e007802d0afa003c0168005006a15c433d802310fe1f84004805f17ed00e600486e3166a014201ac009275233341c58035004621fc3f088750dc64a1c42a823b0072196c02c8aa88073002402f8bca805b4ea40168039006a00246668b35018100e6382800f000a1c9433093a9216900b6002802d0872003c07087250e0a00e45ab8f2305fa1d22016c005002602ac32f85a901f200b40a0403581aa003c3828035100e15bc09c8ac3269d00d600987050c2a04fc007c013000a003c043865f0b5200d427781f907960502007c00f275200d401f800f079600245168009004621f44198a51008e005464f82bb0b323312023c00914a231dca0b40418b3a331201fc035007e02f43078138807f003c17e91e9001d00d60ab8009006a0f2c09c8117008d00d6002866100e604e408b800f004621d440f93030e4a1b8c94380010e4200d42d480ab03061f1c20d803f008222441aa80b080832bd43168ae2807f092452d403580121b8c6708afd11222982013c2931641007610493172105003e04380ab03de004c1e58139001e29944ed89ed041203743078a6a801f021c05581ef0796001409c8013001e2a1c034831f10ea21ec3d8875f0102183c5af400f810e02ac0f783cb02721c1400e836b004e08240078af501ba183c669400f8026468c0078706804f004c64680271995007600980050c560f2c05585a902721c9438287f30c1e045c034887b0ebe00740cc8ce916060d8462e401d8586385c3814013803a00d404f80090026034c30483630152027c004801301a600fc89f8c77013e00d400e80090026034c30480c8807f00fc00ec035013e002400980d3000a1c1408b804100d6503c43a887b103e1d7c029801d0ce2375c02e4053a50e106c00082bb1381010601a809f0012004c069811700a6001433080350dfa027c004801301a60f5c47f86710c12503c43d875f00b900d604f80090026034c1f48005006a045c9438ba916b23314643902b0a3e21d443e88330b2e207c97b851f087a187c00480010af201847988fb114c201040a1839e80c716bc0a74035800a027c004801301a618242d7870500c6083c01f93e90ce2)))) (q (q (ReplayFast.packedGroup 6 0x24002807f003500160048013007e00340118039002a00f402580050dca021c00780410cae01a4442881d00550036007800900b200342098028801b00240068013002a002c00f8337000e445446480d4801f002400a800100da161c00781170026002c058400f8012045c00a8d09253a001c163400d801a002400a800f00321032007c03f004a003c004800d1a1201a40028013029215ec0958389005a045c9a7931100a20ecc1d181ef062a0c141488001003a022402983fe805b00340048d09029204ac8ee80150a81003e01f8005013a1684004800d00d2004c00a8051001e024418a80c1269e022c02081ef01e50096004800d0482103400a80198032001a00dc40d002a001a00cc009269e17e400c400d807e006c02080230026002400286e5004a021c0258069001a0174442881d002a00f401c802ba7260002006c01b0019009600d8023001e0104068801300a20014372838f04b9007e00980808037004c05e40178026002400a85410125004e9d4804f002e0064009802d00350066004807f022e4d3c1508018802f002400b804f00fe2dec0168614802f005c48c804f0037002408b807f001b0014372807300d2003200bc017002638cc0048407009d004e004804f00fe045c009934f00334c44161815a8027008c01c8009002a00f4009803f04c2000200bc0170012013c03f807700d6012c002801d00b6045c04486e5002a221440e803d0002002400a806d1c46010200bc009009e045c03f8089003a001437280150292005c2b78d09269e0a84988857b26da04ac0f782c302060e2409d800100da154c020401780b600360258009002a00f401180b3007200fc28a8cda8013002401a86e7001a003c9438019002d002600f804f0012181400486710062004c01a86e7001a003c94380170d2a027403082091eea08a4034803f062e006c0f78ad9008201ec01c401b852e08841d38862801300c4009800d001e005c00280090a720272004c00d01a2001401a86e7002e003c14b9287001201a401f8317032600742d7846f001a03440028671250e00246ca808d235900660348079007d003600f93a9006a00640f781fd000a003402080971082202c046801b003a13a4000401b803207f400281ef002e00340208097108220540048039038200f434a883b10c21a5c33880630c2900660098017003e006413c8005001a00d4020801b149a0dac24f401b8ce200d400680410ace007c13c8005011a175c00b869506d6006c35e80a91b4e018c00e401b802e00e401a856700ae00241b589a1105a21849ca932f276e1a6c0de81b104fe00fc01782b710521f5c34183470a1212742c24019801a005c34a8009013a4a1c00c80050b42004c020808d0f3a035c33880610836198c26e4019803e0274365801b0032004a00dc01f009e005c34a80d300c1006600f804f250e005c0068695006a01041b58a4d0f3a218436292f709660b5c00c400d801a1b9c01a400d807e0034011804b001200e426d882d06d6074a006c66f003e013c00b800d1c620284012803306d200ac00d80010742102c053841b0706007401c836b00fa400404e803d04de36b2019c08507b20a0a018d3a9003d005e01a8039008e14840188105003e008c0198017003900ce3a3802d0ff615f40008041000a03446c84017803e00b401f800f0c3e08ac91080170652201c00280d10065005e98280170ef500ce0469293000100c600f804f0c12027400f8031005a008c00780011afe204c41f8f7b0afa0012018c03f1f6a0002012c35d0299007e00f8047006a00940118051001201a450f87db053a25e2012c031004a002401a804100a200fc03483150ace1b9c7104025807e007c018802500be0194030868b0182019c15786151bf600ca032c00b0c0a0014060801d0a26003a02fc01f0e4a198485a40338cd642d2018c01f008d009601f8051250e0cdc02f801f00120c146fe806527bd007e01f80250002007c019800500d2014401a80c106d6010418a8364804b0004004803500460414055401f801e007c02d8051250e002401a80390dce486200fd28700a201c4004800f006a1b9c149801f1e9e0004114872122be1804012401f801e4a1c0288071013a007c00280690269007e01a86e7001e0024403801f00461f6c0528000803f201c3078031101d0026004801f0cb6003a00fc01f0081002600f80090082011c02ec6570066001200fc01f00ba00b406080bc80bb01740028659001d017600f805d090a013c005800100a2008c04f80130bd200fa02ec24d0afa033200fc0470013194c02086470d2a017432880050c92007400f824d018a002200fc695019900260fe85a90e4a07fc2d58ad90012049c27c84e7003d03162d4849703ee08d406240d791ca40da049c1cb013e41f2024d223195500560248093002a013c19b805f060a138c06ac04d1d65031613a844d0c8501262998e0f01260124303848c809314cc7078d5500921be400a850080931be429980150c22180c6aa80fb0b160ef41d585d3018a26aa00ac01500921844005404980ea0056380801509420ae400592b116de1ce402440d3881203c2068c025001d03360078655008d01b601c85770079014e2ac855d00a50136036804c8197149402640c98a220132061c51d009900a694b8028816b0c54408407f8c22) (q (ReplayFast.packedGroup 6 0x1b40164053800a003403580ef00a600b2035c06909c6003402c806a80a70134065807d00a601bc167805b0126021e00183f0810301a4271800d00a2020405c86670122002a041c08b01360204002800d00a2020c042807f010e026432b8838813701a4271800d01360276036806a8137138c0068005011e00b4033804d019602360018ecc8117003402b806909c6026c0458005009a02340478efb1d81026e0068057005b01a4271806a80130024016406580120192033c00900cd0266004811480c3002403040498092078a04bc009013502560048b3080a300240284093809238c2048c04922d5023e00483be80830024020408d8012320a045c009191502260048c8c810f0024620408580122cfa041c009190d02060048c9480ff00245c840638196013403180551f0e3b6a031d11308ea018a03ec89f0f3e039a03dc1e5011e3e440978e7c80f319b400380030b5203c446383311ab900fe006803e80ef0024020829d1929002e004800a80eb207c97b80a3000101ce104802680e3002464086e7250e00345aa832d27c50056004801480df0024943406da5ea0092009c04d00c50026001800900261024263406b809a032c0018ec6805b0144290805c800700b40014069801a0fb2023c0350066011c2368fda808f000c01a803312ee00b40238069001a1142034c035000d002e0058a408023004459940498092000a033c05101de0162032c1bf0a420102008c01125c90016306800480c704a40024061802202fa02fc01110f10176008863080b700446874059802213aa02bc0112829014e008941280a30044a01404f80224ee2025d2830009012638a8004808f1bdc002404580222f4a020c01117c100fe0088336807b00440e540398c06001201ac60b000900ce303800480630044157402f8c220012016c719000900a60088ab2804f0044591402580222ffa011c01117ed00860088bfa803b00445fc401b80222fca00bc01101d6025200ac0cb01fa3202009c015000f001c001400f800a013472287191c9d002e0098c87000a18440058005002218443068be107da500c00b829d0022003c0e58fc720dd005e002860d1929004e6408013002219445f0831d039d004e0088be103720014008800305fe325430981cb09c60fb402694031cf9004600d80048007001490180050006004c00e8011066e0cf4215848109f602dc4ff819b195610645ad810d00de033a008c01308260014001842b19fa4b5c19d925b03360bca001c0110006008410a8005002e143c15588f108563c0a008c0050c26004a001c003002e0042001c021042a000c00980050c26120400b8fc724a6093a010c0050c16004e00280210c0e013c7e383ed09c6005c1278013240a000a010c21500060fb400b8020803b005c2eb8215000600741f6802189c6013c692824e803b001400e848120ae175c01482150006005c013401d800a175c00b8025082610ac309801d0d22408c23e847b08cd007600284130856009400b8023003a02bc23c919b223241d409884051d65007600285d7004a104c01193bb0856005c00e811d19fa413488b911b0a96000200ec0250826008c2eb8017003a446480884cd22350076002821500064eec215833b0342066c000801d2252449c83f840502620b7a00ec0210039008e002842b0bae08540018017223a33f40578022804b175c01480248057184c0024029800a184c02a4025804a104c00285d7042a000c00b842b015e009e1fe911c804b0ff42eb82150006005c4ba8ca5223a104c00280030856031c2ca833b033641e42ec90808047000c0638975099a404a010c209009100768968b54802f001400b801b809e104c21540198412060200bc00d000a005c00c861109c500660028017003218440264019802e00644b388b7058a23f4140801a8033001400b860d055e504c00c8eaa8037001407f8017800a18c400e84e30686005ca0a8607003650040648021009a3aec389802301321032011c01d009a138c3188d0f039606d473d40218c62007400d94010192138c29d804d1d75006e00e804d000a13ac00e8015280603bc31880c3002e505430384e306863aec75a8713077e008471884cb003500860108630802f001400e84e3068613ac31885d70c2e1d0c00b8015280603bc0268eb5077e199c8b580219a1e072c0da81051c7d005e2eb801d07ca005a00ec631003a500400a94030a4200143059415024a082446e88df0a6a184c01082af0a8a031c1ea836880430014305941511be14d4762935f008a009200ec4c90c62145400280210c16505430982cb1ee20b1c36f86d90da60af408c801d03f6009456f808310f2000c011821d26be10040b84025800a184c30591bf080a4644a1480c6804744048df80e8803b0b2c46e82af2416504c6e6801d01d10086002860b084e505200fd1491ef5007614b802680230b1c1fa81b700223b9a00dc2af09d6504c0f9909d00330a5c9e8401789c6002c0278625009a3ada009ceb3214a087c87c400f815a2f82004c0050e7a0d2c0078417000a10ac2b781cb002a00242b6800f0c26124c06c8020801312ec004400f800a00541da80050e7a0d2a006d2030009002626180150812001a002c009002a001400688fd00fe058c3f8800705890036002800d001201fc03a8013002a0c143a78016801b) (ReplayFast.packedGroup 4 0x335c01b8651053a003c0a9800719ae004c04489a118ba01d404886611606339c2898bac801f003c6654013800e001404486e7003a335c0068b5b14ca15a40158ce90ca210445d6400f800a00d42908088801300340078009001e00fc2698005007e004c006800f0012377429080651cfa005c01580771d59004e002800d001e141c01a802b007e017410a8e990176004c756829d0035004e01f805f00f5003e0018005001a00d410a8005001e00d400e8ea1001e0034039400f801e00460158004801f003c01f8ec6801f003400280071a3200d4036805900ae014414e8eb10062015410a8edb1d4219cc1048b1b16ba0c5402481e10aae004401d8571009d001e0178005801a138c00286950006005402880cb009a001c01c800f00ae0a740098063006208540fe807900323a82003c0050d2a001c30b400f801a005402680510196000c271803900ae003c31580731d41003e006801500ae001434a804d00a2032c00184e30d1600843398eda800f138c001800d002a0144065804d000e011c01c84a700ce023404b800f020a016a00ac06909c6000c02680151d8d001603484e3001a00cc020809d008200b400284e3001a019c065804d011a023c025805b020a000c727404b810e012a019c06b0066014c246406b8106014e006808100a6))) (q (ReplayFast.packedGroup 3 0xa40a482130026148400d4013801a009c1048003009e002601e90608003001c007800d001200dc009801d0002010401386f3041214e40148093008a01842b38a830fa6268409088410f7e20547b782dc80030a74000801f0043003454380b5153900062d0800d01260084042809516660e5c0f580008043024c14e85a1016a0006000807f170a12545d3401d803a1a54006804100ee021405a807e803b001c34a8521003600660388ba6802f14846694013800a004c00ac02b0049004e0048037001e004c0088cd280271b9400681bf00de2e4c0088b5f1616024c06f843b1761003e004800f002233a2007c007003a) (q (ReplayFast.packedGroup 2 0xc0088a6a8007002c0d98011002e000c0044019800a0064709802b16150066002800d00562d7a009c001001e0034009829d0032006c4f6836d150d006e70980208033003c0008013001a0524109801900060034037804f007a41846d58209008627b200cc0070d2a002c29080188027002c00680270a72) (ReplayFast.packedGroup 1 0x9698005006a003c0008005000e00345ac80230056338414e80b5175100060028013002a004c0078001001a00640a48213000600445af40038412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38617 : (runProg 6 (evenMask 217) (s38617,get4 s38617 0) p38617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h74 h76 h84 h87 h90 h93 h94 h104 h109 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z7228 u28 28),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4976 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 Z1852 116),(R (R Z5652 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2693 116),(R Z6544 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R Z7452 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5217,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2059 104),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2850 u63 63),Z6786,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4365 u63 63) u127 127),(R Z7693 u28 28),(R u65 Z431 65)⟩,⟨Z1427,Z5304,Z1427,Z1427⟩,⟨Z2239,Z5964,Z2239,Z2239⟩,⟨(R u121 Z3060 121),Z6905,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R (R (R Z4646 u63 63) u109 109) u127 127),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5536 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2412,Z6252,Z2412,Z2412⟩,⟨Z3437,(R Z7060 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7268,(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4993,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1885,(R Z5691 u112 112),Z1885,Z1885⟩,⟨Z2722,Z6664,Z2722,Z2722⟩⟩,⟨⟨Z293,Z4088,Z7516,Z293⟩,⟨Z1202,Z5236,Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R Z5799 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6814,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4466 u63 63) u127 127),(R Z7750 u28 28),(R u12 Z548 12)⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R u12 Z2255 12),(R Z6032 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6931,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4696,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R Z5566 u93 93) u112 112),Z1739,Z1739⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3510,(R Z7098 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,Z7326,(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5020 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1945 u40 40),(R (R Z5716 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2769,(R Z6735 u74 74),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z322 71),Z4206,Z7582,(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5257 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5839 u112 112),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2942 57),Z6848,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z606,Z4540,Z606,Z606⟩,⟨Z1608,(R Z5473 u109 109),Z1608,Z1608⟩,⟨(R (R Z2293 u76 76) u112 112),Z6100,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6973,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z782,(R Z4923 u93 93),Z782,Z782⟩,⟨Z1760,Z5596,Z1760,Z1760⟩,⟨(R Z2581 u52 52),Z6400,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3575,(R Z7141 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,Z7419,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5046 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2806 126),Z6756,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4324,Z7614,(R u71 Z363 71)⟩,⟨Z1369,(R Z5278 u112 112),Z1369,Z1369⟩,⟨Z2217,(R (R Z5861 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6886 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z657,(R Z4596 u112 112),Z657,Z657⟩,⟨(R Z1653 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2360 62),Z6176,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3337,Z7035,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z847 65),Z4957,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5616 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u116 Z2642 116),Z6472,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3619,Z7191,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z7240,(R u1 Z14 1)⟩,⟨(R u20 Z926 20),Z4980,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5663,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2698 116),Z6572,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,Z7464,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5222 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2072 104),Z5779,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2857,Z6792,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4392 u93 93) u109 109),Z7705,(R u12 Z496 12)⟩,⟨Z1459,Z5310,Z1459,Z1459⟩,⟨Z2243,Z5980,Z2243,Z2243⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6917,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4654 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5544 u93 93) u112 112),Z1712,Z1712⟩,⟨(R (R Z2449 u109 109) u112 112),Z6268,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3446,(R Z7069 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z7298,(R u65 Z31 65)⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z1895,(R (R Z5701 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2735,(R Z6713 u74 74),Z2735,Z2735⟩⟩,⟨⟨Z297,Z4108,(R Z7527 u28 28),Z297⟩,⟨Z1224,Z5241,Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6825,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4484 u109 109),(R Z7763 u28 28),(R u12 Z555 12)⟩,⟨Z1564,Z5452,Z1564,Z1564⟩,⟨Z2259,Z6048,Z2259,Z2259⟩,⟨(R u62 Z3182 62),Z6938,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6328,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7103 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z7337,(R u65 Z67 65)⟩,⟨Z1084,(R (R Z5028 u63 63) u127 127),Z1084,Z1084⟩,⟨(R u104 Z1952 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u62 Z2774 62),(R Z6740 u74 74),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4228 u112 112),(R Z7590 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5262,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2189,(R Z5844 u112 112),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z6853,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R (R Z4552 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5480 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2308,(R Z6112 u74 74),Z2308,Z2308⟩,⟨(R (R Z3315 u112 112) u127 127),Z6979,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4927,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1765,(R Z5601 u112 112),Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6416,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3591,(R Z7154 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3832,Z7430,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1114,(R (R Z5053 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6761,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4332,Z7639,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1375,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1375,Z1375⟩,⟨Z2222,(R (R Z5867 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3018,(R Z6890 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z675,Z4610,Z675,Z675⟩,⟨(R Z1658 u94 94),(R (R Z5513 u93 93) u109 109),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2367 62),Z6192,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,(R Z7042 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z4962,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1818,Z1818⟩,⟨(R u116 Z2646 116),(R Z6493 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,Z7195,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7248 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4985,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u116 Z1860 116),Z5670,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2706 116),Z6592,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z268,Z3879,(R Z7491 u28 28),Z268⟩,⟨(R u20 Z1189 20),(R (R Z5228 u93 93) u112 112),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u104 Z2079 104),(R (R Z5785 u63 63) u127 127),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6800,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z535,(R Z4416 u93 93),Z7727,Z535⟩,⟨Z1471,(R Z5421 u93 93),Z1471,Z1471⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨(R u116 Z3106 116),Z6921,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4671 u63 63) u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1724,Z1724⟩,⟨(R (R Z2453 u109 109) u127 127),Z6292,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3454,(R Z7073 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7303,Z35⟩,⟨Z1047,Z5008,Z1047,Z1047⟩,⟨Z1903,(R (R Z5707 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2746,Z6717,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4118 u63 63) u127 127),Z7538,(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5245,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2151,(R (R Z5816 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u116 Z2922 116),Z6835,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u12 Z564 12),Z4506,Z7770,(R u12 Z564 12)⟩,⟨(R Z1579 u63 63),(R Z5457 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2270,Z6060,Z2270,Z2270⟩,⟨(R u62 Z3193 62),Z6948,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4726 u63 63) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1752,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R Z7120 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3806,(R Z7359 u28 28),Z88⟩,⟨Z1090,(R Z5036 u112 112),Z1090,Z1090⟩,⟨(R u104 Z1962 104),(R Z5736 u112 112),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2783 62),(R Z6745 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R Z7596 u28 28),(R u7 Z335 7)⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2200,(R Z5850 u112 112),Z2200,Z2200⟩,⟨(R u121 Z2956 121),Z6865,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4568,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1638,(R Z5491 u112 112),Z1638,Z1638⟩,⟨Z2318,(R Z6128 u74 74),Z2318,Z2318⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨Z1790,Z5606,Z1790,Z1790⟩,⟨(R u116 Z2599 116),Z6436,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3609,Z7174,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3854,Z7438,(R Z189 u76 76)⟩,⟨(R Z1124 u94 94),Z5209,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5759,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2825,(R Z6769 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4342 u112 112),Z7663,Z387⟩,⟨Z1384,(R Z5295 u112 112),Z1384,Z1384⟩,⟨Z2226,(R (R Z5872 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z3032 57),(R Z6894 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z682,(R (R Z4620 u63 63) u127 127),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5517 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z6208,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,(R Z7047 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u20 Z868 20),(R Z4967 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1833,(R Z5636 u112 112),Z1833,Z1833⟩,⟨Z2651,Z6504,Z2651,Z2651⟩,⟨Z3651,(R Z7205 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z7254 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z4989,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u116 Z1864 116),(R (R Z5679 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6632,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z288,Z4064,Z7506,Z288⟩,⟨Z1197,(R Z5232 u93 93),Z1197,Z1197⟩,⟨Z2083,(R (R Z5789 u109 109) u112 112),Z2083,Z2083⟩,⟨(R (R Z2900 u52 52) u64 64),Z6809,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4422,(R Z7737 u28 28),(R Z543 u76 76)⟩,⟨(R u62 Z1510 62),(R Z5429 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2251 12),Z6015,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u116 Z3117 116),Z6925,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4689 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1730,Z1730⟩,⟨(R Z2477 u64 64),Z6305,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3501,(R Z7078 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z7314,(R u1 Z39 1)⟩,⟨(R Z1072 u87 87),Z5012,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z1922 u109 109),Z5712,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2761,Z6727,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R Z7568 u28 28),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5251 u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2164,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2164,Z2164⟩,⟨(R u57 Z2938 57),(R Z6842 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4523 u109 109),Z7793,(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5468,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2289 u112 112),Z6077,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z774,(R (R Z4730 u63 63) u127 127),Z774,Z774⟩,⟨Z1756,Z5589,Z1756,Z1756⟩,⟨Z2556,Z6368,Z2556,Z2556⟩,⟨Z3545,(R (R Z7128 u28 28) u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R Z7401 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,(R Z5040 u112 112),Z1100,Z1100⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨(R u62 Z2790 62),Z6751,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4252 u63 63) u127 127),Z7602,(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5274,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2208,Z5857,Z2208,Z2208⟩,⟨(R u121 Z2960 121),Z6878,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,(R (R Z4587 u63 63) u127 127),Z652,Z652⟩,⟨Z1649,(R (R Z5498 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u62 Z2351 62),(R Z6148 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7019,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z827 1),Z4935,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,Z5612,Z1803,Z1803⟩,⟨Z2632,(R Z6456 u28 28),Z2632,Z2632⟩,⟨Z3614,Z7180,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7446 u28 28),Z194⟩,⟨(R u7 Z1132 7),Z5213,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5769 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2831,Z6782,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R Z7688 u28 28),(R u65 Z424 65)⟩,⟨Z1391,Z5300,Z1391,Z1391⟩,⟨Z2235,Z5910,Z2235,Z2235⟩,⟨(R u121 Z3047 121),(R Z6900 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4636 u109 109),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5522 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2403,Z6236,Z2403,Z2403⟩,⟨Z3425,(R Z7055 u74 74),Z3425,Z3425⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4972 u93 93) u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 Z1845 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2657,Z6524,Z2657,Z2657⟩,⟨Z3661,Z7219,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,Z7232,(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z4977 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1853,Z5653,Z1853,Z1853⟩,⟨(R u116 Z2694 116),(R Z6548 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7455,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5218,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2062 104),Z5774,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2851 u63 63),Z6787,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4366 u63 63) u127 127),(R Z7694 u28 28),(R Z436 u74 74)⟩,⟨(R u90 Z1433 90),(R (R Z5306 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2240,Z5968,Z2240,Z2240⟩,⟨(R Z3069 u127 127),Z6909,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R Z5538 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),(R Z6256 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3439,(R Z7061 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z7294,(R u65 Z28 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4995 u112 112),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1888,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1888,Z1888⟩,⟨Z2723,Z6672,Z2723,Z2723⟩⟩,⟨⟨Z294,(R Z4090 u109 109),Z7518,Z294⟩,⟨Z1206,Z5237,Z1206,Z1206⟩,⟨(R u121 Z2117 121),(R Z5800 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2911 116),Z6815,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4467 u63 63) u127 127),(R Z7751 u28 28),(R u12 Z550 12)⟩,⟨Z1554,(R (R Z5442 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6934,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4706 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R (R Z5568 u93 93) u112 112),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z6320,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7099 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,Z7332,(R u65 Z62 65)⟩,⟨Z1077,(R Z5022 u112 112),Z1077,Z1077⟩,⟨(R Z1948 u40 40),(R Z5718 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2770,(R Z6737 u74 74),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z324 71),Z4208,Z7584,(R u71 Z324 71)⟩,⟨(R u90 Z1316 90),Z5258,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5841 u112 112),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2943 57),Z6849,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨Z1609,(R Z5474 u112 112),Z1609,Z1609⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6104 u74 74),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u126 Z3301 126),Z6975,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z787,Z4924,Z787,Z787⟩,⟨Z1761,(R (R Z5597 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2582 u52 52),Z6404,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3577,(R Z7142 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z7420,Z141⟩,⟨Z1106,Z5047,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4327,Z7619,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1372,(R (R Z5284 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2219,(R (R Z5862 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6887 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z660,Z4602,Z660,Z660⟩,⟨(R Z1654 u94 94),(R Z5509 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2362 62),Z6180,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,(R Z7037 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R Z4958 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5618 u112 112),Z1815,Z1815⟩,⟨(R u116 Z2643 116),Z6480,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3620,(R Z7192 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7242,(R u1 Z15 1)⟩,⟨Z943,Z4981,Z943,Z943⟩,⟨(R u104 Z1857 104),(R Z5665 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z2700 116),Z6576,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,Z3876,Z7470,Z247⟩,⟨(R u7 Z1149 7),(R Z5224 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2075 104),Z5780,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6794,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4400 u93 93),Z7708,(R u12 Z499 12)⟩,⟨Z1461,(R (R Z5311 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2244,Z5984,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),Z6918,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4660 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1713,(R Z5546 u93 93),Z1713,Z1713⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6272,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3447,(R Z7070 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7299,(R u65 Z32 65)⟩,⟨Z1032,(R Z5005 u112 112),Z1032,Z1032⟩,⟨Z1897,Z5702,Z1897,Z1897⟩,⟨Z2740,Z6714,Z2740,Z2740⟩⟩,⟨⟨Z298,Z4112,Z7533,Z298⟩,⟨Z1228,Z5242,Z1228,Z1228⟩,⟨(R Z2131 u109 109),(R (R Z5810 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u116 Z2917 116),(R Z6829 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4486 u112 112),(R Z7765 u28 28),(R u12 Z557 12)⟩,⟨Z1574,(R (R Z5453 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u12 Z2260 12),Z6052,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u62 Z3183 62),Z6939,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z754,(R (R Z4718 u63 63) u127 127),Z754,Z754⟩,⟨Z1746,(R Z5577 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6335,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7106 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,Z7347,(R u65 Z68 65)⟩,⟨Z1086,(R Z5031 u109 109),Z1086,Z1086⟩,⟨(R u104 Z1954 104),(R Z5732 u112 112),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2777 62),(R Z6741 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4240,(R Z7591 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5263,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2194,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z6855,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z623,Z4556,Z623,Z623⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2310,(R Z6116 u74 74),Z2310,Z2310⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4928,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1773,Z5602,Z1773,Z1773⟩,⟨(R u116 Z2589 116),Z6420,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3594,(R Z7159 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3833,Z7431,(R u12 Z159 12)⟩,⟨Z1115,(R (R Z5055 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5754 u112 112),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2815 126),Z6763,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4334,(R Z7646 u28 28),(R u71 Z368 71)⟩,⟨Z1376,(R Z5292 u112 112),Z1376,Z1376⟩,⟨Z2223,(R (R Z5868 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z3020 57),(R (R Z6891 u28 28) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z676,Z4614,Z676,Z676⟩,⟨Z1659,(R (R Z5514 u93 93) u112 112),Z1659,Z1659⟩,⟨(R u62 Z2368 62),(R Z6196 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3378,(R (R Z7043 u28 28) u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),Z4963,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5632 u112 112),Z1820,Z1820⟩,⟨(R u116 Z2647 116),(R Z6495 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3644,Z7196,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z7250 u28 28),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4986,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R (R Z5671 u63 63) u127 127),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u116 Z2709 116),Z6600,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z269,Z3881,Z7495,Z269⟩,⟨(R u20 Z1193 20),(R Z5229 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5786,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6802,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z538,(R (R (R Z4418 u63 63) u93 93) u127 127),Z7729,Z538⟩,⟨Z1472,(R (R Z5423 u93 93) u109 109),Z1472,Z1472⟩,⟨Z2248,Z6000,Z2248,Z2248⟩,⟨(R u116 Z3114 116),(R Z6922 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4672 u63 63) u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1725,(R (R Z5551 u93 93) u109 109),Z1725,Z1725⟩,⟨Z2458,Z6296,Z2458,Z2458⟩,⟨Z3456,(R Z7074 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7304,(R u1 Z36 1)⟩,⟨Z1049,Z5009,Z1049,Z1049⟩,⟨(R Z1919 u109 109),Z5708,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2755,Z6719,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4119 u63 63) u127 127),Z7553,(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5246 u63 63) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2157,(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),Z2157,Z2157⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6839 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4510 u63 63) u127 127),Z7772,(R (R u12 Z569 12) u28 28)⟩,⟨Z1585,(R (R Z5463 u63 63) u127 127),Z1585,Z1585⟩,⟨Z2271,Z6068,Z2271,Z2271⟩,⟨(R (R u62 Z3194 62) u64 64),Z6950,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4727 u63 63) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1753,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6356,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,(R Z7121 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,Z7364,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1097,(R Z5037 u112 112),Z1097,Z1097⟩,⟨(R u104 Z1963 104),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2786 62),(R Z6747 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4249 u63 63) u127 127),Z7598,(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5267 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2202,(R (R (R Z5851 u63 63) u112 112) u127 127),Z2202,Z2202⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4576,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1639,(R Z5492 u112 112),Z1639,Z1639⟩,⟨Z2319,(R (R Z6132 u28 28) u74 74),Z2319,Z2319⟩,⟨Z3323,(R Z6998 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4932,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R (R Z5607 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2602 116),Z6440,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3610,Z7175,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3858,Z7440,(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),Z5210,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5760 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z6773,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R Z4344 u112 112),Z7669,(R u1 Z392 1)⟩,⟨Z1385,(R Z5296 u112 112),Z1385,Z1385⟩,⟨Z2230,Z5890,Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z6895 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z687,(R (R Z4624 u109 109) u112 112),Z687,Z687⟩,⟨(R u1 Z1675 1),(R Z5518 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6212,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3386,(R Z7049 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z877 20),(R Z4968 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R (R Z5637 u63 63) u112 112) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2652,Z6508,Z2652,Z2652⟩,⟨Z3654,Z7209,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7259,(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R (R Z4990 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,(R Z5683 u109 109),Z1871,Z1871⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6644,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z290,(R Z4068 u93 93),Z7508,Z290⟩,⟨(R u20 Z1199 20),(R Z5233 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2086 57),(R Z5792 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6810,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4424,(R Z7738 u28 28),(R Z544 u76 76)⟩,⟨(R u62 Z1515 62),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2252 12),Z6016,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3120 u122 122),Z6926,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4690 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1731,(R (R Z5561 u93 93) u109 109),Z1731,Z1731⟩,⟨(R (R Z2479 u40 40) u64 64),Z6307,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3503,(R Z7079 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7320,(R u1 Z40 1)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5014 u112 112),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z1923 u109 109),Z5713,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2764,(R Z6731 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R Z4197 u93 93),Z7572,(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5252,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2167,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2167,Z2167⟩,⟨(R u57 Z2939 57),(R Z6844 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R Z4524 u109 109),Z7837,Z599⟩,⟨(R (R Z1604 u87 87) u127 127),Z5470,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6079,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u126 Z3201 126),Z6965,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4731 u63 63) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1757,(R Z5591 u112 112),Z1757,Z1757⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,⟨Z3550,(R (R Z7131 u28 28) u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,Z7412,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1101,(R (R (R Z5041 u63 63) u112 112) u127 127),Z1101,Z1101⟩,⟨Z1975,(R (R Z5742 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u62 Z2792 62),Z6753,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4313 u93 93),Z7604,(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z5858,Z2210,Z2210⟩,⟨(R u121 Z2961 121),Z6880,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R Z4590 u109 109),Z653,Z653⟩,⟨Z1650,(R (R Z5502 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u62 Z2354 62),(R Z6160 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3328,Z7023,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4936 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5613,Z1805,Z1805⟩,⟨(R Z2635 u52 52),Z6460,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,Z7182,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7447 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5214 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R Z5770 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2838,(R Z6783 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),Z4359,(R Z7689 u28 28),(R u65 Z427 65)⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2236,Z5930,Z2236,Z2236⟩,⟨(R u121 Z3048 121),Z6901,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4640 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5525 u93 93) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2405,Z6240,Z2405,Z2405⟩,⟨Z3427,(R Z7056 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z907 90),(R Z4973 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 Z1849 104),(R (R Z5649 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2658,Z6532,Z2658,Z2658⟩,⟨Z3663,Z7221,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,Z7235,(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z4978 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5656 u112 112),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),(R Z6560 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,Z7457,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5219,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2068 104),Z5777,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2852,Z6789,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4367 u63 63) u127 127),Z7699,(R u12 Z453 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5307,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2241,Z5972,Z2241,Z2241⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),Z6260,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3443,(R Z7062 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7295,(R u65 Z29 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5000,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1893,Z5694,Z1893,Z1893⟩,⟨Z2731,Z6692,Z2731,Z2731⟩⟩,⟨⟨Z295,(R Z4092 u109 109),(R Z7522 u28 28),Z295⟩,⟨Z1222,Z5238,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u104 Z2912 104),Z6818,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4468 u63 63) u127 127),(R Z7755 u28 28),(R u12 Z551 12)⟩,⟨Z1555,Z5445,Z1555,Z1555⟩,⟨(R u12 Z2257 12),Z6040,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4707 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R Z5569 u93 93) u112 112),Z1741,Z1741⟩,⟨(R u57 Z2518 57),Z6324,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z7100 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R Z7333 u28 28),(R u65 Z64 65)⟩,⟨Z1079,Z5025,Z1079,Z1079⟩,⟨(R Z1950 u40 40),(R (R Z5724 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2771,(R (R Z6738 u28 28) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z326 71),Z4220,(R Z7588 u28 28),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5260 u109 109),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z5842 u63 63) u112 112) u127 127),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2945 57),Z6850,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R (R Z4550 u63 63) u127 127),Z615,Z615⟩,⟨Z1614,Z5475,Z1614,Z1614⟩,⟨Z2299,(R Z6108 u74 74),Z2299,Z2299⟩,⟨(R u126 Z3303 126),Z6976,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z798,Z4925,Z798,Z798⟩,⟨Z1762,Z5598,Z1762,Z1762⟩,⟨(R Z2584 u52 52),Z6408,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3579,(R Z7148 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3829,Z7425,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1108,(R (R Z5050 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z6758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4328,Z7627,(R u71 Z365 71)⟩,⟨Z1373,(R Z5287 u109 109),Z1373,Z1373⟩,⟨Z2220,Z5863,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6888 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,Z4604,Z663,Z663⟩,⟨(R Z1655 u94 94),(R Z5510 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2364 62),Z6184,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,(R Z7038 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R Z4959 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R (R Z5624 u63 63) u127 127),Z1816,Z1816⟩,⟨(R u116 Z2644 116),Z6484,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3632,Z7193,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7244,(R u1 Z16 1)⟩,⟨Z958,(R Z4983 u109 109),Z958,Z958⟩,⟨(R u116 Z1858 116),Z5666,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2703 116),Z6580,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z259,Z3877,Z7483,Z259⟩,⟨Z1182,(R Z5225 u93 93),Z1182,Z1182⟩,⟨(R (R u104 Z2077 104) u112 112),(R (R Z5782 u63 63) u127 127),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R Z2874 u87 87),Z6795,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4408 u93 93),Z7714,(R u12 Z503 12)⟩,⟨Z1469,(R (R Z5312 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6919,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4666 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5547 u93 93),Z1718,Z1718⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6280,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3451,(R Z7071 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7300,(R u65 Z33 65)⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1898,(R (R Z5704 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2741,Z6715,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z302 7),Z4116,Z7535,(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5243,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2136,(R (R Z5813 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u104 Z2920 104),Z6830,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4488 u112 112),(R Z7767 u28 28),(R u12 Z559 12)⟩,⟨(R Z1577 u63 63),Z5454,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2261 12),Z6055,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u62 Z3191 62),Z6940,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,(R (R Z4719 u63 63) u127 127),Z758,Z758⟩,⟨Z1749,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6340,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7112 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R Z7353 u28 28),(R u65 Z71 65)⟩,⟨Z1087,(R Z5032 u109 109),Z1087,Z1087⟩,⟨Z1957,(R Z5734 u112 112),Z1957,Z1957⟩,⟨(R u62 Z2780 62),(R Z6742 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4244,(R Z7593 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨Z2196,(R Z5847 u112 112),Z2196,Z2196⟩,⟨(R u121 Z2954 121),Z6859,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z625,(R Z4560 u109 109),Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5488 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2313,(R Z6120 u74 74),Z2313,Z2313⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4929 u109 109),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1787,Z5604,Z1787,Z1787⟩,⟨(R u116 Z2590 116),Z6424,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3596,(R Z7160 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3835,(R Z7434 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1121,(R (R Z5056 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5755,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2816 126),Z6764,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4338 u109 109),(R Z7649 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1377,(R Z5293 u112 112),Z1377,Z1377⟩,⟨Z2224,(R (R Z5870 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u57 Z3021 57),(R Z6892 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z677,(R (R Z4618 u63 63) u127 127),Z677,Z677⟩,⟨(R u1 Z1663 1),(R Z5515 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6200,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7044 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z859,(R (R Z4965 u63 63) u127 127),Z859,Z859⟩,⟨Z1822,(R Z5633 u112 112),Z1822,Z1822⟩,⟨(R u116 Z2648 116),(R Z6496 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3645,Z7198,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7251 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4987,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 Z1862 104),(R Z5673 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6620,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z270,Z4056,Z7497,Z270⟩,⟨(R u20 Z1194 20),(R Z5230 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5787 u63 63) u127 127),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2878,Z6806,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7734 u28 28),(R Z540 u76 76)⟩,⟨(R u62 Z1504 62),(R Z5426 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2249 12),Z6004,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u116 Z3115 116),Z6923,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4680,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R Z5552 u93 93) u112 112),Z1726,Z1726⟩,⟨Z2461,Z6300,Z2461,Z2461⟩,⟨Z3458,(R Z7075 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7308,(R u1 Z37 1)⟩,⟨Z1056,Z5010,Z1056,Z1056⟩,⟨Z1920,(R Z5709 u109 109),Z1920,Z1920⟩,⟨Z2757,Z6720,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4120 u63 63) u127 127),Z7561,(R u7 Z309 7)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2159,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2159,Z2159⟩,⟨(R u104 Z2924 104),(R Z6840 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4511 u63 63) u127 127),Z7778,(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5466 u112 112),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2276,Z6072,Z2276,Z2276⟩,⟨(R u126 Z3195 126),Z6953,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4728 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1754,Z5587,Z1754,Z1754⟩,⟨(R u121 Z2550 121),Z6360,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3531,(R Z7122 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,Z7398,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1098,(R Z5038 u112 112),Z1098,Z1098⟩,⟨(R u104 Z1965 104),Z5739,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2787 62),Z6748,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4250 u63 63) u127 127),Z7599,(R u7 Z337 7)⟩,⟨Z1359,(R Z5270 u112 112),Z1359,Z1359⟩,⟨Z2206,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2206,Z2206⟩,⟨(R u121 Z2958 121),Z6870,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4582,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1640,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1640,Z1640⟩,⟨Z2320,(R Z6136 u74 74),Z2320,Z2320⟩,⟨Z3324,Z7003,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z817 1),Z4933,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5608,Z1793,Z1793⟩,⟨(R Z2611 u122 122),Z6448,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3611,Z7176,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3859,(R Z7444 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5211,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2828,Z6779,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),Z4348,Z7674,(R u1 Z398 1)⟩,⟨Z1389,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1389,Z1389⟩,⟨Z2233,Z5902,Z2233,Z2233⟩,⟨(R u57 Z3034 57),(R Z6897 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z693,(R Z4628 u109 109),Z693,Z693⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3388,(R Z7050 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z895 90),(R Z4969 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5641,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2655,Z6512,Z2655,Z2655⟩,⟨Z3656,(R Z7217 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7261,(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z4991,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1876,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1876,Z1876⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6652,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨Z291,Z4072,(R Z7512 u28 28),Z291⟩,⟨(R u20 Z1200 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2089 57),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2905 116),Z6811,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z545,Z4434,(R Z7740 u28 28),Z545⟩,⟨(R u62 Z1516 62),Z5431,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨Z3124,Z6928,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4691 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,(R (R Z5562 u93 93) u109 109),Z1734,Z1734⟩,⟨(R (R Z2480 u40 40) u64 64),Z6308,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3505,(R Z7089 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),Z5018,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨Z2766,(R Z6732 u74 74),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z319 71),(R Z4199 u93 93),Z7577,(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5254,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2173,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2173,Z2173⟩,⟨(R u57 Z2940 57),(R Z6845 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,(R Z4528 u112 112),Z7850,Z602⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5471,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6080,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u126 Z3202 126),Z6968,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4732 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1758,Z5593,Z1758,Z1758⟩,⟨Z2566,Z6380,Z2566,Z2566⟩,⟨Z3572,(R (R Z7133 u28 28) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R Z7413 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1102,Z5043,Z1102,Z1102⟩,⟨Z1977,(R (R Z5746 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u126 Z2800 126),(R Z6754 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4316 u93 93),Z7605,(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,(R (R Z5859 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u121 Z2962 121),(R Z6884 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4592 u109 109),Z654,Z654⟩,⟨Z1651,(R (R Z5505 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u62 Z2356 62),(R Z6168 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5614,Z1808,Z1808⟩,⟨(R Z2637 u52 52),Z6464,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,Z7185,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R Z7449 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5215 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5771 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z6784,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z428 65),Z4360,(R Z7690 u28 28),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R (R Z5302 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨(R u121 Z3058 121),Z6902,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4642 u109 109),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2406,Z6244,Z2406,Z2406⟩,⟨Z3428,(R (R Z7058 u28 28) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u90 Z908 90),(R Z4974 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5650,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2659,(R Z6533 u28 28),Z2659,Z2659⟩,⟨Z3665,Z7223,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R Z7238 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z922 20),Z4979,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z1855 104),(R (R Z5662 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 Z2697 116),(R Z6568 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,Z7458,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),(R (R Z5778 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2854,Z6790,Z2854,Z2854⟩⟩,⟨⟨Z493,(R (R Z4368 u63 63) u127 127),Z7704,Z493⟩,⟨Z1450,(R (R Z5309 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2242,Z5976,Z2242,Z2242⟩,⟨(R (R Z3092 u52 52) u64 64),Z6914,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4652 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R (R Z5543 u93 93) u109 109),Z1706,Z1706⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6264,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3445,(R Z7064 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7297 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5001 u63 63) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1894,(R (R Z5697 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2732,Z6708,Z2732,Z2732⟩⟩,⟨⟨Z296,Z4100,(R Z7525 u28 28),Z296⟩,⟨Z1223,(R Z5240 u112 112),Z1223,Z1223⟩,⟨(R u121 Z2123 121),Z5805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2914 104),Z6823,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u12 Z553 12),Z4478,(R Z7756 u28 28),(R u12 Z553 12)⟩,⟨Z1556,(R Z5447 u112 112),Z1556,Z1556⟩,⟨(R u12 Z2258 12),Z6044,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u62 Z3181 62),Z6937,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4712,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6325,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7101 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z7334,(R u65 Z65 65)⟩,⟨Z1082,Z5027,Z1082,Z1082⟩,⟨(R u104 Z1951 104),(R (R Z5725 u109 109) u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2772,(R Z6739 u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),(R Z4224 u109 109),(R Z7589 u28 28),(R u71 Z327 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5261 u112 112),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5843 u112 112),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2946 57),Z6852,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,(R (R Z4551 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1628 u28 28) u64 64),Z5476,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2304,(R Z6111 u74 74),Z2304,Z2304⟩,⟨(R u126 Z3305 126),Z6978,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z805 u76 76),Z4926,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1764,Z5599,Z1764,Z1764⟩,⟨Z2585,(R Z6412 u28 28),Z2585,Z2585⟩,⟨Z3589,(R Z7152 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3830,Z7428,(R u20 Z157 20)⟩,⟨Z1112,Z5051,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6760,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4330,Z7637,(R u71 Z366 71)⟩,⟨Z1374,(R Z5288 u109 109),Z1374,Z1374⟩,⟨Z2221,(R (R Z5865 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6889 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z666,Z4608,Z666,Z666⟩,⟨(R Z1656 u94 94),(R Z5511 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,(R Z7040 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z853 65),Z4961,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R (R Z5625 u109 109) u112 112),Z1817,Z1817⟩,⟨(R u116 Z2645 116),Z6492,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3635,Z7194,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7245,(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4984 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R u116 Z2704 116),Z6588,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z267,Z3878,Z7489,Z267⟩,⟨(R u20 Z1187 20),(R (R Z5227 u93 93) u109 109),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u104 Z2078 104) u112 112),Z5783,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6796 u28 28),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z519,(R Z4412 u93 93),Z7719,Z519⟩,⟨Z1470,(R Z5418 u93 93),Z1470,Z1470⟩,⟨(R u12 Z2246 12),(R Z5992 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u116 Z3105 116),Z6920,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4670 u63 63) u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5548 u93 93),Z1723,Z1723⟩,⟨(R (R Z2452 u112 112) u127 127),Z6284,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3452,(R (R Z7072 u28 28) u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7301,(R u65 Z34 65)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1900,(R (R Z5706 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2744,Z6716,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4117 u63 63) u127 127),Z7536,(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5244,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2141,(R (R Z5815 u63 63) u127 127),Z2141,Z2141⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6833,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u12 Z561 12),Z4500,Z7769,(R u12 Z561 12)⟩,⟨(R Z1578 u63 63),(R Z5456 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2262 12),Z6056,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 Z3192 62),Z6942,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4720 u63 63) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1750,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1750,Z1750⟩,⟨(R u121 Z2544 121),Z6348,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,(R (R Z7118 u28 28) u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3805,(R Z7356 u28 28),(R Z87 u74 74)⟩,⟨Z1088,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1088,Z1088⟩,⟨(R u104 Z1961 104),(R Z5735 u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2781 62),(R Z6744 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z334,Z4246,(R Z7594 u28 28),Z334⟩,⟨Z1352,Z5265,Z1352,Z1352⟩,⟨Z2198,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z6863,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z626,(R Z4564 u112 112),Z626,Z626⟩,⟨Z1637,(R Z5489 u112 112),Z1637,Z1637⟩,⟨Z2316,(R Z6124 u74 74),Z2316,Z2316⟩,⟨Z3321,Z6988,Z3321,Z3321⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4930 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1788,Z5605,Z1788,Z1788⟩,⟨Z2596,Z6428,Z2596,Z2596⟩,⟨Z3608,Z7173,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3840,Z7435,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5208 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5758,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2818 126),Z6767,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4340 u109 109),Z7654,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1378,(R Z5294 u112 112),Z1378,Z1378⟩,⟨Z2225,(R (R Z5871 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u57 Z3022 57),(R Z6893 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z680,(R (R Z4619 u63 63) u127 127),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5516 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z6204,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R Z7046 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z864,(R Z4966 u93 93),Z864,Z864⟩,⟨Z1827,(R Z5635 u112 112),Z1827,Z1827⟩,⟨(R u116 Z2649 116),Z6500,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3647,Z7199,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R Z7253 u28 28),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),Z4988,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5678,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6628,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨Z287,Z4062,Z7501,Z287⟩,⟨(R u20 Z1195 20),(R Z5231 u93 93),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R Z5788 u63 63) u127 127),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z6808 u28 28),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7735 u28 28),(R Z541 u76 76)⟩,⟨(R u62 Z1509 62),(R Z5427 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2250,Z6008,Z2250,Z2250⟩,⟨Z3116,Z6924,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5557 u93 93),Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),Z6304,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3469,(R Z7076 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7309,(R u1 Z38 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5011 u63 63) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z1921 u109 109),(R Z5710 u112 112),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2758,Z6725,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z310 7),Z4195,Z7567,(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),Z5248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,(R Z5828 u109 109),Z2162,Z2162⟩,⟨(R u57 Z2935 57),(R Z6841 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4512 u63 63) u127 127),Z7791,(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5467,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2282,Z6076,Z2282,Z2282⟩,⟨(R u126 Z3197 126),Z6955,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z773,(R (R Z4729 u63 63) u127 127),Z773,Z773⟩,⟨Z1755,Z5588,Z1755,Z1755⟩,⟨(R u121 Z2551 121),(R Z6364 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,(R Z7124 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3822,Z7400,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1099,(R Z5039 u112 112),Z1099,Z1099⟩,⟨(R u104 Z1966 104),Z5740,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2789 62),Z6749,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4251 u63 63) u127 127),Z7601,(R u7 Z339 7)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨Z2207,(R (R Z5856 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u121 Z2959 121),Z6871,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4586 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1642,Z5495,Z1642,Z1642⟩,⟨Z2348,(R Z6144 u74 74),Z2348,Z2348⟩,⟨Z3325,Z7016,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z823 1),Z4934,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,(R Z5610 u112 112),Z1799,Z1799⟩,⟨Z2613,Z6452,Z2613,Z2613⟩,⟨Z3613,(R Z7178 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R Z7445 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5212,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5768 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2829,Z6780,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z405 1),Z4352,Z7682,(R u1 Z405 1)⟩,⟨Z1390,Z5299,Z1390,Z1390⟩,⟨Z2234,Z5906,Z2234,Z2234⟩,⟨(R u121 Z3046 121),(R Z6898 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4632 u109 109),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1692 65),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,Z6232,Z2402,Z2402⟩,⟨Z3390,(R Z7053 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z897,(R (R Z4971 u93 93) u109 109),Z897,Z897⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5642 u63 63) u127 127),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2656,Z6520,Z2656,Z2656⟩,⟨Z3658,Z7218,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7266,(R u65 Z26 65)⟩,⟨(R u20 Z982 20),Z4992,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,(R Z5689 u112 112),Z1879,Z1879⟩,⟨Z2719,Z6660,Z2719,Z2719⟩⟩,⟨⟨Z292,Z4080,Z7513,Z292⟩,⟨(R u20 Z1201 20),Z5235,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2095 57),(R Z5796 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2909 116),Z6812,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4465 u63 63) u127 127),(R Z7742 u28 28),(R u12 Z547 12)⟩,⟨(R u62 Z1520 62),Z5433,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2254,Z6028,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6929,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4692 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1735,Z1735⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,⟨Z3509,(R (R Z7097 u28 28) u74 74),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7325,(R u1 Z42 1)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5019,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨Z2767,(R Z6733 u74 74),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z320 71),(R Z4200 u93 93),(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5255,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),(R (R (R Z5837 u63 63) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2941 57),(R Z6847 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨Z1606,(R (R Z5472 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2292 u76 76),Z6092,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z777 12),Z4922,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1759,Z5594,Z1759,Z1759⟩,⟨Z2579,Z6392,Z2579,Z2579⟩,⟨Z3574,(R Z7139 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,Z7417,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z6755,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4319,Z7608,(R u71 Z362 71)⟩,⟨Z1368,(R Z5277 u109 109),Z1368,Z1368⟩,⟨Z2213,Z5860,Z2213,Z2213⟩,⟨(R u121 Z2963 121),(R Z6885 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z655,(R Z4594 u112 112),Z655,Z655⟩,⟨Z1652,(R (R Z5507 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u62 Z2358 62),Z6172,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3335,Z7026,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4955,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5615,Z1813,Z1813⟩,⟨(R u116 Z2640 116),Z6468,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3617,Z7189,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R Z7450 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2057 104),(R Z5772 u112 112),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2849 u63 63),Z6785,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R Z7691 u28 28),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),Z5303,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2238,(R Z5960 u74 74),Z2238,Z2238⟩,⟨(R u121 Z3059 121),Z6903,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4644 u109 109),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5532 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2408,Z6248,Z2408,Z2408⟩,⟨Z3430,(R Z7059 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z909,(R Z4975 u93 93),Z909,Z909⟩,⟨(R u104 Z1851 104),(R (R Z5651 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2665,(R Z6536 u28 28),Z2665,Z2665⟩,⟨Z3666,Z7224,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38617 ok38617)
