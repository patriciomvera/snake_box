import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33720 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 828759099599880230) (lf 90117)) (node (lf 819750800901554310) (lf 1053959967663112232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 1117004865827717196) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234498218) (lf 6124985639985762959368) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 918820095555379332) (lf 123154362794024) (lf 1044957171689521246) (lf 918820095555379332)) (node (lf 1450033) (lf 8265096202707324796972) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 15435874394) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007735) (lf 8560145008904202862600) (lf 1007735) (lf 1007735))) (node (node (lf 1220741) (lf 954848888546983964) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130507969470382092) (lf 15101304989) (lf 15101304989)) (node (lf 2105581) (lf 1071933684510670860) (lf 2105581) (lf 2105581))) (node (node (lf 86321998758028) (lf 8412679153700431380508) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 15301640250) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130522264866586662) (lf 15906676933) (lf 15906676933)) (node (lf 3391779) (lf 8191210135125922136086) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1597603) (lf 3408231) (lf 999890383050162214) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1117024657037197352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 7969669054559328321544) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 12214255627) (lf 972885277557702724) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 8486511174787770613804) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 126459138850916) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 94568469331996) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550665754) (lf 8634103147273783115830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008928926440472734) (lf 1130525562193559572) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260675) (lf 828753600833699860) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 8634112140179386712092) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 112163071557696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 1130507971886301232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391789) (lf 765696603746287642) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3408249) (lf 972878686393663536) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 918828887084318764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794641) (lf 8855446078252865290324) (lf 794641) (lf 794641)) (node (lf 13503521126143666798638) (lf 999873890375434248) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 918834384642457654) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1130484879457419272) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 8191048000041778364428) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605059720) (lf 1008892084880883740) (lf 118759605059720) (lf 118759605059720)) (node (lf 11732417495893667069982) (lf 1116998268757737530) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1153045214564942040) (lf 137999044313114) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244301) (lf 855765297758978068) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 11543085096) (lf 6644097059) (lf 6644097059)) (node (lf 7047012361) (lf 8412724209487914467392) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642341) (lf 1130514569895690302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277119) (lf 1044926379994693664) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 105562176487435) (lf 882809992917844030) (lf 221195)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076869) (lf 8634085150467459645526) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584194609) (lf 792708305905909768) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1130522262853320712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531562716496056) (lf 7010555458514021908492) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10604470418) (lf 7896125283639350624284) (lf 10604470418) (lf 10604470418)) (node (lf 1441187618913386528) (lf 1053958868151468090) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15772442787) (lf 16845832224) (lf 15772442787) (lf 15772442787)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 125355869618308) (lf 1080969471201902632) (lf 125355869618308) (lf 125355869618308)) (node (lf 113813212455107) (lf 954875277229064268) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549880550) (lf 1130534361910591562) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490125) (lf 104458302767136) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 909828290939273254) (lf 286731)) (node (lf 8486322024707295297670) (lf 1053965465221333032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 8634085144969901506636) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 7231790284410349322248) (lf 7584194667) (lf 7584194667))) (node (node (lf 253969) (lf 327687) (lf 8560172060188781084734) (lf 253969)) (node (lf 35737416622121) (lf 116559775957036) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 16107044954) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007699) (lf 7969876220142187741192) (lf 1007699) (lf 1007699))) (node (node (lf 117108525670533) (lf 10469310492) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 1008906378532306998) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927826794610844) (lf 1130525561656688652) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 17249018097) (lf 8560262104693537964044) (lf 17249018097) (lf 17249018097))) (node (node (lf 120956816359564) (lf 1026906483659063324) (lf 120956816359564) (lf 120956816359564)) (node (lf 6778691653) (lf 15704342586) (lf 6778691653) (lf 6778691653)) (node (lf 61029942616103) (lf 1130500274902138922) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260711) (lf 1044917583901933590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 8781650069469870669862) (lf 1409359877)) (node (lf 129204227498147) (lf 7084369473998944649260) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 6125012661583527231496) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 12885426187) (lf 8560262135479863541828) (lf 1187857)) (node (lf 132504104607917) (lf 8634103141776224976940) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 131956697071716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 14563860629) (lf 7822239228152575868956) (lf 14563860629) (lf 14563860629)) (node (lf 4094124077) (lf 8855491097756464660534) (lf 4094124077) (lf 4094124077)) (node (lf 122609909481630) (lf 1130494776001740822) (lf 122609909481630) (lf 122609909481630)) (node (lf 3350935) (lf 765693305211404308) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 128653330300956) (lf 14966579351) (lf 14966579351)) (node (lf 5839118407) (lf 8486457142587358347328) (lf 5839118407) (lf 5839118407)) (node (lf 1071984270166999206) (lf 1130525564072607792) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178801) (lf 972878684917268506) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3506553) (lf 7969849220534656024624) (lf 73735)) (node (lf 97318390292621) (lf 1008900880973905964) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 7010510420318724866056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 1466517) (lf 1008906378532044854) (lf 1466517) (lf 1466517)) (node (lf 136903762043093) (lf 1130494775062216712) (lf 136903762043093) (lf 136903762043093)) (node (lf 1117028512710705334) (lf 882782497342226444) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 10469457948) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 112156226453562) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 138001058578458) (lf 6913040483) (lf 6913040483)) (node (lf 3162383) (lf 909808493555925012) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 5973254153) (lf 9150593972437638709312) (lf 5973254153) (lf 5973254153)) (node (lf 66527500738601) (lf 1130534361105285182) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 1071950177184858144) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 123154362793995) (lf 999903583229689918) (lf 42334217805837)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 125358687682646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 855785093397463048) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190509573) (lf 1080990363466727526) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 8412634131997808754742) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 1130531058946473992) (lf 6510321755) (lf 6510321755)) (node (lf 1007707) (lf 855785093665898508) (lf 1007707) (lf 1007707))) (node (node (lf 51129505521691) (lf 8486421093999130017820) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231119024) (lf 1008923970718318650) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 59930162520133) (lf 138002265882656) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195163) (lf 792716002487304214) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 112156226453544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576194228418) (lf 8634031101774372962380) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 59930565173291) (lf 5682227753418909384712) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391829) (lf 972885277557686304) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1071957877524906022) (lf 1204357)) (node (lf 57727649128457) (lf 1080989262411497512) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472097464460) (lf 8855464088253328293964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194661) (lf 8191020976244990836744) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044590002182) (lf 819749693805658123) (lf 1044939574134489150) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 8855401020266358947884) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 8634112177562782056544) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 909801896486158344) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 1080963973643976758) (lf 2039993) (lf 2039993)) (node (lf 53332690034719) (lf 137998641659924) (lf 53332690034719) (lf 53332690034719)) (node (lf 17248952513) (lf 828747003763834900) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228128799) (lf 8412724189696705167388) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 7896125303430559924288) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 138000118366250) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408169) (lf 101165404782618) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 7969786166841337839658) (lf 4630683653)) (node (lf 128654404575394) (lf 819749696221659180) (lf 128654404575394) (lf 128654404575394)) (node (lf 16040845519) (lf 117661971955796) (lf 16040845519) (lf 16040845519)) (node (lf 15906480301) (lf 8559982879317617229832) (lf 15906480301) (lf 15906480301))) (node (node (lf 139277) (lf 1035940073541779532) (lf 1044953867785797702) (lf 139277)) (node (lf 1080969475564880044) (lf 126455380754476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 8412535038512355262492) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 918839882200645690) (lf 4094009373) (lf 4094009373)) (node (lf 6510338081) (lf 1130507970141470742) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7969786154746709934100) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 94561892663336) (lf 53330676293649) (lf 53330676293649)) (node (lf 581701) (lf 116561118134336) (lf 581701) (lf 581701)) (node (lf 1908841) (lf 138001461477438) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8781532969282489057306) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3375485) (lf 8781532981377116962864) (lf 1122439)) (node (lf 15906250925) (lf 1116987273641410604) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 128657088397396) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796814) (lf 8191102041038283653128) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 737287) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 12214288438) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885015) (lf 1130507969201946632) (lf 16711885015) (lf 16711885015)) (node (lf 1693419988264583256) (lf 828753600296828940) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 864776896402423836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 1053954470104891450) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3293455) (lf 1071938082557181972) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 6040272936) (lf 15235080355) (lf 15235080355)) (node (lf 860169) (lf 125357211287616) (lf 860169) (lf 860169)) (node (lf 7584161833) (lf 1130534361507938372) (lf 7584161833) (lf 7584161833)) (node (lf 3227975) (lf 1071953475719790624) (lf 3227975) (lf 3227975)))) (node (node (node (lf 86321394720901) (lf 954848891969896476) (lf 1044942878038360132) (lf 86321394720901)) (node (lf 12819243183) (lf 8412634126500250615852) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 131955757547606) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153054011731837160) (lf 999900281473581064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1243039678052057092) (lf 16107233392) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322647) (lf 7896161326730020814902) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 1130488178260787212) (lf 6510321749) (lf 6510321749)) (node (lf 1007709) (lf 1044936278015803404) (lf 1007709) (lf 1007709))) (node (node (lf 51129505521685) (lf 954848888949997596) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 123151745499194) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170628) (lf 138004682096672) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391773) (lf 882806692101259286) (lf 3391773) (lf 3391773))) (node (node (lf 56628540137507) (lf 963886874261880872) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 7231754255613330292744) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359063) (lf 127550328717344) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 8781505954281794551846) (lf 1335431)) (node (lf 1333122667527872520) (lf 1117019159478976552) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 647243) (lf 126457528238156) (lf 647243) (lf 647243)) (node (lf 7315693613) (lf 828744803935240200) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 11543085063) (lf 8560262132181328658494) (lf 1695889)) (node (lf 62125695639569) (lf 1053936877918961708) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 1071931485487415304) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 8412490002516081475612) (lf 14429642899) (lf 14429642899)) (node (lf 34638576115739) (lf 8634085132875273601078) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913148743045081579550) (lf 138001058529300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195139) (lf 101165002129428) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 8486421113790339317824) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 1130531061228175402) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244331) (lf 972862187813208090) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 1071950177185087530) (lf 13221568645)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 794701) (lf 1117009263874228308) (lf 794701) (lf 794701)) (node (lf 62129856929839) (lf 855758700152094728) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 1035944471588290644) (lf 8560289168072744091736) (lf 3288604689)) (node (lf 3959873587) (lf 9150666019036560490540) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 136355548954736) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 7231817308207136849932) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165137297544) (lf 918820090991296540) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356211759) (lf 1008911876090232890) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738600517664) (lf 1130522263792844822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260681) (lf 101165002440724) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516225552) (lf 963864884028997672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 860231) (lf 117660629778496) (lf 860231) (lf 860231)) (node (lf 7584161895) (lf 138003608961118) (lf 7584161895) (lf 7584161895)) (node (lf 3359035) (lf 8191327230915257237530) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 1071953475719970864) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 7896071249239915102252) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1026938369496268886) (lf 14430134419) (lf 14430134419)) (node (lf 1076488969238724782) (lf 8191120055436793167880) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 8265006136212335362102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570708) (lf 137997836664840) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136904835801273) (lf 7453250294686092181516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86871888846994) (lf 8633941003393546321948) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738356162593) (lf 963886874261880890) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 1130534358689366042) (lf 15772475619) (lf 15772475619)) (node (lf 3277077) (lf 82468069965846) (lf 3277077) (lf 3277077))) (node (node (lf 1876131) (lf 954868679756480552) (lf 1876131) (lf 1876131)) (node (lf 58829979623499) (lf 128655746220096) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 138004682096710) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195211) (lf 118759604551712) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95118293049477) (lf 1116978478555529244) (lf 130854232637510) (lf 95118293049477)) (node (lf 16040452267) (lf 9150503889449974857772) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217476) (lf 15033172058) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731804336) (lf 855758700689211400) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10537312403) (lf 774704900767809564) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8855392018564662329398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1130496974353940492) (lf 6241820701) (lf 6241820701)) (node (lf 14020074998952721350716) (lf 909804095509413900) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85837127663780156267462668) (lf 8634031075386093895708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235326147) (lf 1053965465221333050) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 1130507971215212582) (lf 15369789637) (lf 15369789637)) (node (lf 3211553) (lf 1044936278686892054) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120685952419553286) (lf 1117009263874179112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 1008918473160212556) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411962059) (lf 8781280757807751200776) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391835) (lf 1071984262045827104) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 855785095410728998) (lf 155653)) (node (lf 1035923583015338118) (lf 1117010363385823272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 13690945612) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224435015574619766954) (lf 6493920521460625080328) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 918828891648401540) (lf 126450682626059) (lf 1071984267011932264) (lf 918828891648401540)) (node (lf 26941189365801) (lf 8412670155297269645356) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1080992560946430042) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8781505937789120135176) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 1008892084880736284) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 8412679167994082541622) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 137998105100300) (lf 14832804045) (lf 14832804045)) (node (lf 2105565) (lf 8191264172823892541452) (lf 2105565) (lf 2105565))) (node (node (lf 120956816408724) (lf 9150548916650155622428) (lf 120956816408724) (lf 120956816408724)) (node (lf 5704818755) (lf 1053968763756265530) (lf 5704818755) (lf 5704818755)) (node (lf 1062977070778040516) (lf 1130525563401519142) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162407) (lf 882787995034877974) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873787397950718084) (lf 3457383) (lf 1044926379994955814) (lf 873787397950718084)) (node (lf 90068884478223274941366282) (lf 16107044904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 131955086458956) (lf 6375989323) (lf 6375989323)) (node (lf 15906726093) (lf 8191029983444245594120) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 475147) (lf 999906875724578884) (lf 1695903)) (node (lf 106114751783085) (lf 8634085127377715462188) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068439) (lf 8855491123045232099428) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8560289124092278980616) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 819740897981153308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 125356540198966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160269340830) (lf 1130534358286712852) (lf 123160269340830) (lf 123160269340830)) (node (lf 3285391) (lf 747678906701889556) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 126454307012636) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 7896161332227578953792) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941351) (lf 138000521019440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440941) (lf 792718201510559770) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 999900284157935664) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 954857684640153644) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 925713) (lf 9150593983432754987092) (lf 925713) (lf 925713)) (node (lf 13503521126143398363182) (lf 1044909887320227848) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 1008923970718318603) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 954863182198292534) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1130485978969063432) (lf 8120901717) (lf 8120901717)) (node (lf 16577781975) (lf 8781343810401557757964) (lf 16577781975) (lf 16577781975))) (node (node (lf 118759605043336) (lf 1026906483658801180) (lf 118759605043336) (lf 118759605043336)) (node (lf 11732412989545260630046) (lf 12885426234) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140752589668572) (lf 1130494776270176282) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260685) (lf 882786895523250196) (lf 3260685) (lf 3260685))) (node (node (lf 10699552943005631823907) (lf 864791188308672552) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 729157) (lf 8486511185782886891584) (lf 729157) (lf 729157)) (node (lf 7584161893) (lf 1130522266477199422) (lf 7584161893) (lf 7584161893)) (node (lf 3350935) (lf 792726996127137824) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 112159246352395) (lf 104465953243198) (lf 352267)) (node (lf 4228243499) (lf 8633941012189639344172) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 8855446079352376918102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 7453277314084833198088) (lf 7584161841) (lf 7584161841))) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7896125297933001785398) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 1130525561388253192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058409375531192) (lf 792710504929165324) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1286173) (lf 918820091930968092) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1080980466318344250) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 138001460477984) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 1116998268757737512) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8265096220299510841420) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880548) (lf 1130531064717836382) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178833) (lf 972881979022753824) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 972878685722574886) (lf 286739)) (node (lf 26940786663433) (lf 15033172008) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 9150593979034708475980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742821) (lf 666607516339306504) (lf 7315742821) (lf 7315742821))) (node (node (lf 385035) (lf 1105960) (lf 8781532989073698357310) (lf 385035)) (node (lf 35737416605737) (lf 8265105209906579554348) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 16643981402) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 8191237149027105013768) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 6715389547731715719196) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 1026920777310224438) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 8781650055176219508748) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 1053928081825939484) (lf 1302559) (lf 1302559)) (node (lf 5704818693) (lf 16107044922) (lf 5704818693) (lf 5704818693)) (node (lf 57731273252903) (lf 138001058709546) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 1071939182068809750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 95669055742114) (lf 7527091331768779194412) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449862223) (lf 8634040113371674230868) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 7231817306008113594376) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 954875280248963148) (lf 999910174259494982) (lf 1140957193)) (node (lf 132503030833297) (lf 8855464070661142249516) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068054) (lf 136354743648356) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 666609715362562060) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 7896026204447548293148) (lf 12416376969) (lf 12416376969)) (node (lf 4094124061) (lf 128655075131446) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1130496975025029142) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8781415872393642328084) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 131951865233436) (lf 14966841503) (lf 14966841503)) (node (lf 6912860231) (lf 8634031095177303195712) (lf 6912860231) (lf 6912860231)) (node (lf 1108013067185963174) (lf 1044931878828441648) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3539321) (lf 8560145030894435418160) (lf 188423)) (node (lf 11611234445) (lf 1026915279751823404) (lf 11611234445) (lf 11611234445)) (node (lf 6107603027) (lf 125358553464916) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 7231871349203642138632) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 1117010364392734806) (lf 3422724115) (lf 3422724115)) (node (lf 1515669) (lf 1026920777309962294) (lf 1515669) (lf 1515669)) (node (lf 14564384981) (lf 1130496974085505032) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 76970511826956) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 7527136358968959959068) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 1008918473160097850) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181475939) (lf 1130507970409906202) (lf 7181475939) (lf 7181475939)) (node (lf 3211535) (lf 972858889278636052) (lf 3211535) (lf 3211535))) (node (node (lf 1859747) (lf 105557411708968) (lf 1859747) (lf 1859747)) (node (lf 7046995977) (lf 123158187999296) (lf 7046995977) (lf 7046995977)) (node (lf 7047258153) (lf 138001863196740) (lf 7047258153) (lf 7047258153)) (node (lf 3522881) (lf 855780690384781344) (lf 3522881) (lf 3522881)))) (node (node (node (lf 80999653353768227677749252) (lf 131950455947275) (lf 1044939579503476798) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 7822338316140471222316) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 126458199326806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074417) (lf 882806691161735176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243008891726479364) (lf 15435874315) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015642841239) (lf 8486421108292781178934) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 1130534357481406472) (lf 6241869909) (lf 6241869909)) (node (lf 1007675) (lf 101164465569804) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 8633995046589074866204) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441922744) (lf 1026938369496236090) (lf 140750441922744) (lf 140750441922744)) (node (lf 59930430971973) (lf 138003205521440) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244315) (lf 7969786155846221561878) (lf 3244315) (lf 3244315))) (node (node (lf 56628003282983) (lf 1008918473160097832) (lf 56628003282983) (lf 56628003282983)) (node (lf 128656686547147) (lf 8855392030659290234956) (lf 128656686547147) (lf 128656686547147)) (node (lf 59930564976683) (lf 630578716770140168) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 999906875724562464) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 7231979452087373643814) (lf 1335429)) (node (lf 1333122667527872550) (lf 1117018059967332392) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 8707854107422429315212) (lf 9150611993433217990732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 8559955857719852957704) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187975) (lf 963864887317676076) (lf 1071961172301365310) (lf 1187975)) (node (lf 62125695672337) (lf 9150548925446248644652) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907479) (lf 126458870415456) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056439) (lf 972852292208869384) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044239291965446) (lf 7822194192156302082076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 12214550582) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1130494775867523092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17248821441) (lf 7010456383720266088468) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 8634085118581622439964) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 918839883140268096) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 1130514568553513002) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457321) (lf 855768595756744730) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 999900283755282474) (lf 9463472261)) (node (lf 128654538793122) (lf 8264961094718503436332) (lf 128654538793122) (lf 128654538793122)) (node (lf 647245) (lf 1008922871206723668) (lf 647245) (lf 647245)) (node (lf 1957999) (lf 747672307484590088) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 13690830859) (lf 1071975465952673862) (lf 2214731785)) (node (lf 1080961229026328720) (lf 8855491092258906521644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 9150666053121420951658) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 8486322014807327686684) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 954868679756480570) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1130511268676403222) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 8781442893991406600212) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796176) (lf 864785690750451752) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047012421) (lf 8265105220901695832128) (lf 7047012421) (lf 7047012421)) (node (lf 66527500755045) (lf 16845832262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359031) (lf 909811792090808346) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3391869) (lf 972874282441424944) (lf 1237127)) (node (lf 15906218125) (lf 11543199788) (lf 15906218125) (lf 15906218125)) (node (lf 14295916739) (lf 9150666041026793046100) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913796782) (lf 8560036922513145774088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 1106010) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 7527136373262611120182) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 1130511267736879112) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988130267224) (lf 7453232280287582666764) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590957989897477251082) (lf 8265006121918684200988) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015575691422) (lf 1080976068271767610) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772459235) (lf 1130522264061280282) (lf 15772459235) (lf 15772459235)) (node (lf 3326223) (lf 8560262109091584475156) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 128649974464552) (lf 12013887651) (lf 12013887651)) (node (lf 7047159817) (lf 8634112159970596012096) (lf 7047159817) (lf 7047159817)) (node (lf 8121032745) (lf 138002265882694) (lf 8121032745) (lf 8121032745)) (node (lf 3260743) (lf 104465953177632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 95118293082253) (lf 963856091224653852) (lf 118759604551750) (lf 95118293082253)) (node (lf 16040468655) (lf 8486421102795223040044) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 136353804124246) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445818464107210014896) (lf 1044936277747367944) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312403) (lf 16107044875) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 954863182601158710) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 137998104789004) (lf 6510321741) (lf 6510321741)) (node (lf 893021) (lf 7453340366678639755276) (lf 893021) (lf 893021))) (node (node (lf 51129505521677) (lf 8265096193911231774748) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 128649974726714) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 1130496976098770982) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490077) (lf 101165136658454) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996997) (lf 8412679180088710447180) (lf 5167996997) (lf 5167996997)) (node (lf 109412288176133265261609034) (lf 630578719320277000) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408215) (lf 130849266253856) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 882796791127900198) (lf 1597575)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (node (lf 647239) (lf 8855491109851092566092) (lf 647239) (lf 647239)) (node (lf 7315497005) (lf 7010438362724686807048) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 11543085067) (lf 8781623061066245931070) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 1080958476085837868) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511405016791359471638) (lf 131956428636256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056419) (lf 8191264170624869285896) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 8486276978811053899804) (lf 14429708439) (lf 14429708439)) (node (lf 34638576050203) (lf 8855446061760190873654) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 1130507970007253012) (lf 123710025162959) (lf 123710025162959)) (node (lf 3219847) (lf 855765297221861396) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 8634103132980131954716) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 8633995066380284166208) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643239) (lf 1130534359763107882) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260715) (lf 747682205236772890) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 8781623050071129653290) (lf 10000375941)) (node (lf 59926672416811) (lf 8855256905078282829868) (lf 59926672416811) (lf 59926672416811)) (node (lf 925773) (lf 14227816532) (lf 925773) (lf 925773)) (node (lf 62129856897103) (lf 882780298318970888) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 270353) (lf 1080980467862077524) (lf 8781695132953935151192) (lf 270353)) (node (lf 3691405347) (lf 131952938975276) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 138001460928574) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 693631313126834188) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757323341960) (lf 954848888547131420) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356211743) (lf 1026926274868150330) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212121) (lf 1130525562327777302) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 972878684514615316) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1053936877918584872) (lf 1335331) (lf 1335331)) (node (lf 581641) (lf 1008911876090445888) (lf 581641) (lf 581641)) (node (lf 8121032807) (lf 138004280049768) (lf 8121032807) (lf 8121032807)) (node (lf 3391803) (lf 8781695098869074690074) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907717) (lf 3506557) (lf 8191327243009885143088) (lf 9731907717)) (node (lf 3288719399) (lf 864785692495446060) (lf 3288719399) (lf 3288719399)) (node (lf 963886882651390098) (lf 1117010363385856086) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1974385) (lf 828759097586614280) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1080987064931844192) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8412580088802280210486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 909801899371872264) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153058410315186392) (lf 8191120057635816423436) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86871888846994) (lf 9150449837458353291292) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738221944865) (lf 116554273030202) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504007363) (lf 137999849668640) (lf 15504007363) (lf 15504007363)) (node (lf 3162391) (lf 828753600967917590) (lf 3162391) (lf 3162391))) (node (node (lf 1417349) (lf 1008911876090232872) (lf 1417349) (lf 1417349)) (node (lf 58829979639883) (lf 9150666030031676768320) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 1130522267282505802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342667) (lf 122058139484192) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112710479093893) (lf 10469212171) (lf 1044946176573243466) (lf 112710479093893)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 1053967664244621402) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011597586608) (lf 7453340364479616499720) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295408787) (lf 85765799608348) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1130500272888872972) (lf 6241755165) (lf 6241755165)) (node (lf 2105595) (lf 972854491232124940) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1080987063388209210) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1130511269750145062) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952352403462) (lf 14227767336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497029) (lf 1026932871938129996) (lf 7315497029) (lf 7315497029)) (node (lf 131407411765419) (lf 5534689829625983565832) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 882806693175001126) (lf 286725)) (node (lf 1035927981061849222) (lf 131948912263208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 828743704423596040) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 918828892453732493) (lf 131950455947304) (lf 882809985267433534) (lf 918828892453732493)) (node (lf 35737416622125) (lf 8634031084182186917932) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 1117021358502264922) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 882780298453483528) (lf 974931) (lf 974931))) (node (node (lf 1745045) (lf 1026906483658653724) (lf 1745045) (lf 1745045)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 1941725) (lf 8781559983183671934988) (lf 1941725) (lf 1941725))) (node (node (lf 120956816408716) (lf 117658213859356) (lf 120956816408716) (lf 120956816408716)) (node (lf 5704884293) (lf 15435874362) (lf 5704884293) (lf 5704884293)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 972859988790263830) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3359083) (lf 8560262118987189125158) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 16643981352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 8559964864919107715080) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 954868683179196480) (lf 1044942872669372484) (lf 1695919)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568621101266) (lf 128658162139236) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1728691) (lf 8781650052977196253192) (lf 1728691) (lf 1728691))) (node (node (lf 10134659209) (lf 7084369465202851627036) (lf 10134659209) (lf 10134659209)) (node (lf 94905178115550791936065562) (lf 8634112154473037873206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123160269275294) (lf 1130488178931875862) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 8560036929110215540756) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 8855491083462813499420) (lf 14966579355) (lf 14966579355)) (node (lf 5839052867) (lf 8265096213702441074752) (lf 5839052867) (lf 5839052867)) (node (lf 1108016365787996386) (lf 1130514568956166192) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457325) (lf 855785094605422618) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1044936280431722544) (lf 1613957)) (node (lf 11068532865974057410572) (lf 963864884029112364) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12396716473472877428752) (lf 123159530176596) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 132507192090855) (lf 6494001586253917896712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1204243) (lf 1026938371845161046) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 963870381587251254) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1130488177992351752) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 101164465258508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1053928081825677340) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 954875276826345530) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668568) (lf 1130496975293464602) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293453) (lf 7969876226739257507860) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 918834384642424872) (lf 1368227) (lf 1368227)) (node (lf 860229) (lf 8634085138372831739968) (lf 860229) (lf 860229)) (node (lf 62129454227497) (lf 1130525565012131902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 101166478606368) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 116557292929035) (lf 909831590682116158) (lf 614411)) (node (lf 7449468971) (lf 8855301941074556616748) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 9150593984532266614870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 8191147077034557440008) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 918834385582129206) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 1044909888193232904) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056315) (lf 7969786150348663422988) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236565) (lf 8265060165114212745244) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 14227767354) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430972003) (lf 138001863180320) (lf 59930430972003) (lf 59930430972003)) (node (lf 3326231) (lf 8781415873493153955862) (lf 3326231) (lf 3326231))) (node (node (lf 30239321546787) (lf 12885426216) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206375243971) (lf 8412670172889455689804) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1130534363252768862) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 999903577189629984) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1035953265466703912) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 123158993305676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742797) (lf 7453151213295266594824) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 327691) (lf 972881979022819390) (lf 385055)) (node (lf 26941055115281) (lf 8412679162496524402732) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834326425623) (lf 8634103170363527299168) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 8560172030501967134728) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 774704901707366428) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 1035927976699183158) (lf 1581241) (lf 1581241)) (node (lf 53332690034775) (lf 1130485979774369812) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018049) (lf 8781695091172493295628) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 1116978477548650524) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 16643981370) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 1130507971483648042) (lf 61029808365607) (lf 61029808365607)) (node (lf 3326247) (lf 8560262110191096102934) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 7231916403891613597738) (lf 1409392645)) (node (lf 1053937981860438178) (lf 7822239236948668891180) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 8855401042256591503444) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 693629114103578632) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 112156226453515) (lf 1071967769371164742) (lf 2214731789)) (node (lf 132504104607889) (lf 125355869110316) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101206) (lf 8855491124144743727206) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549))) (node (node (lf 14563860617) (lf 819740900128636956) (lf 14563860617) (lf 14563860617)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 6510338137) (lf 1130500273559961622) (lf 6510338137) (lf 6510338137)) (node (lf 3482023) (lf 7010555462912068419604) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 136349911810076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6912925767) (lf 8855392024062220468288) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365787996326) (lf 1130531061630828592) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244337) (lf 882790194058133530) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3187075) (lf 882802288686039088) (lf 319495)) (node (lf 15906218155) (lf 1053936877918699564) (lf 15906218155) (lf 15906218155)) (node (lf 6107619411) (lf 126458065109076) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 747672309632122888) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 12349489300) (lf 1035927976698921014) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930391) (lf 1130500272620437512) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 909804095509102604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 7822284264148849655836) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 1026932871938015290) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181492323) (lf 1130511268944838682) (lf 7181492323) (lf 7181492323)) (node (lf 3244303) (lf 999880487445512212) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 112155286781992) (lf 11476983971) (lf 11476983971)) (node (lf 860249) (lf 8486529200181396406336) (lf 860249) (lf 860249)) (node (lf 8121098345) (lf 1130522266879852612) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 96761721258016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000833945388945089052676) (lf 136348502523915) (lf 107764488126532) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 7896125292435443646508) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 8855491115348650704982) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856689) (lf 101164197134344) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981046450943836164) (lf 1117021359509012586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 8855355989767643299894) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 1130484879725854732) (lf 6241869901) (lf 6241869901)) (node (lf 2056427) (lf 972878683977744396) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922736) (lf 1080981565829988410) (lf 140750441922736) (lf 140750441922736)) (node (lf 107598678076773038304280644) (lf 138003608223776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 8781442895090918227990) (lf 3277083) (lf 3277083))) (node (node (lf 56628540153895) (lf 1117004865827602472) (lf 56628540153895) (lf 56628540153895)) (node (lf 128656552321218) (lf 9150539935839179931724) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076801067) (lf 6124949611188743929864) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473749) (lf 1044942872669356064) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 855775193363628070) (lf 1597573)) (node (lf 10920940892388331929608) (lf 15301640232) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1062970472097415308) (lf 125358016593996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194605) (lf 8781316786604770230280) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302673) (lf 1035922481355735084) (lf 7969903271426765963326) (lf 1302673)) (node (lf 35737416572945) (lf 117659287601196) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 8855491120846208843872) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 999873890375745544) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 7895981168451274506268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 8412724203990356328502) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913153249393756454942) (lf 1130496974890811412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1157561459784024256) (lf 7231817312605183361044) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 1130522265135022122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522857) (lf 882790193923620890) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1044936280029069354) (lf 10000343173)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 794703) (lf 1053958868151517268) (lf 794703) (lf 794703)) (node (lf 62129856929895) (lf 792708304429383688) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 1044957166320730182) (lf 3288473609)) (node (lf 1080969475564880016) (lf 9150638997438796218412) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5973401685) (lf 131957099724906) (lf 5973401685) (lf 5973401685)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 100066027552796) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 963875879145439290) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321697) (lf 137998776188950) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 855785094202769428) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652048) (lf 918828887084204072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294601) (lf 8634040102376557953088) (lf 4765294601) (lf 4765294601)) (node (lf 7047274597) (lf 138002266783818) (lf 7047274597) (lf 7047274597)) (node (lf 3424567) (lf 999883785980395546) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3416479) (lf 999895880608301104) (lf 1368199)) (node (lf 1062946280693907596) (lf 7527136367765052981292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 131955623329876) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913600174) (lf 7231889363602151653384) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013707411) (lf 737291) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 74774642999304) (lf 16711885013) (lf 16711885013)) (node (lf 136905775456473) (lf 8191102043237306908684) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897410068490) (lf 8412580074508629049372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1117004865827602490) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (node (lf 3195157) (lf 8781695095570539806740) (lf 3195157) (lf 3195157))) (node (node (lf 15235113123) (lf 475176) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 126456722931776) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 138003608223814) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 107764488110112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112710479126669) (lf 85770967400476) (lf 122058139484230) (lf 112710479126669)) (node (lf 11745452199) (lf 8633995055385167888428) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1053965465221333082) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 1071957875511640072) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220755) (lf 16644104312) (lf 1220755) (lf 1220755)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 892989) (lf 882782497476739084) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 8412670146501176623132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 737338) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418583777348) (lf 1130500274633703462) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3522845) (lf 972878684648833046) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 1053958868151468072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241755211) (lf 9150548943038434689100) (lf 6241755211) (lf 6241755211)) (node (lf 109412288176133265261609002) (lf 7453115184498247565320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490135) (lf 999917870841004064) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 7969876236634862157862) (lf 1335443)) (node (lf 58827831877675) (lf 1080992560946429992) (lf 58827831877675) (lf 58827831877675)) (node (lf 778319) (lf 9150639015030982262860) (lf 778319) (lf 778319)) (node (lf 110016382146554406048989228) (lf 7231799291609604079624) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1433735) (lf 864791188308672523) (lf 8781695118660283990078) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 11543461932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 136354475212896) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 8560199052099731406856) (lf 2056403) (lf 2056403))) (node (node (lf 14429905047) (lf 8633850931400998748188) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 9150593966940080570422) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025162911) (lf 137998641971220) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227907) (lf 882786895388737556) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 9150611967044938924060) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 8855355995265201438784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 138001058758704) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309867) (lf 6494019610548032061466) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155205) (lf 3252619) (lf 882806693846089776) (lf 1155205)) (node (lf 11068316686594672508940) (lf 100067101294636) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7584096333) (lf 8412724220483030745172) (lf 7584096333) (lf 7584096333)) (node (lf 61030076833871) (lf 74771488571400) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 401425) (lf 1117009264881107028) (lf 8781695136252470034526) (lf 401425)) (node (lf 1499315) (lf 136350985551916) (lf 1499315) (lf 1499315)) (node (lf 8120901719) (lf 138002266234954) (lf 8120901719) (lf 8120901719)) (node (lf 16712130791) (lf 7453178237092054122508) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605059732) (lf 963856087936090140) (lf 118759605059732) (lf 118759605059732)) (node (lf 96111964126363120197550110) (lf 1053947873035026490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490649) (lf 1130531059885998102) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178765) (lf 999900282278887444) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 1080958476085461032) (lf 2886000675) (lf 2886000675)) (node (lf 7047159879) (lf 1053947873035239488) (lf 7047159879) (lf 7047159879)) (node (lf 66527500754985) (lf 138004682702958) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 101166210138144) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79174032212100) (lf 3539325) (lf 8560262124484747264048) (lf 79174032212100)) (node (lf 4228259887) (lf 8265006130714777223212) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 14362034262) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 7010555456314998652936) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8486367065097252634678) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 909801899774525448) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315186360) (lf 8781415867995595816972) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10604478619) (lf 105563585773596) (lf 10604478619) (lf 10604478619)) (node (lf 1441187619047702576) (lf 1008922871206674490) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504007331) (lf 138000118136864) (lf 15504007331) (lf 15504007331)) (node (lf 3211543) (lf 747680006213517334) (lf 3211543) (lf 3211543))) (node (node (lf 1876141) (lf 1026926274868150312) (lf 1876141) (lf 1876141)) (node (lf 99739700883462732043010058) (lf 131954281152576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 1130525565817438282) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391821) (lf 127555697704992) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552966797) (lf 112159246352424) (lf 1044953873154637912) (lf 112711552966797)) (node (lf 16040452263) (lf 7896161321232462676012) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 15301640282) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958563) (lf 7969849198544423469064) (lf 958563) (lf 958563))) (node (node (lf 1286293) (lf 864776894657396764) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 101164466003980) (lf 15101305045) (lf 15101305045)) (node (lf 2056429) (lf 999876089399001100) (lf 2056429) (lf 2056429))) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 15033172026) (lf 15235375299) (lf 15235375299)) (node (lf 15906709733) (lf 137999849930790) (lf 15906709733) (lf 15906709733)) (node (lf 3277089) (lf 855766397270605846) (lf 3277089) (lf 3277089))) (node (node (lf 127005875298467) (lf 117653784674344) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167947789) (lf 1053954470105006156) (lf 5167947789) (lf 5167947789)) (node (lf 129207851638955) (lf 5682263782215928414216) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473755) (lf 7453250308979743342630) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 101166210400294) (lf 155659)) (node (lf 1035927981531652230) (lf 737320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 8486511192379956658252) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 7010429355525432049672) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707908) (lf 136348502523944) (lf 7969876249829001691198) (lf 918828892453707908)) (node (lf 62125695688749) (lf 8855392013067104190508) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 15704342618) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007715) (lf 7453367386077380771848) (lf 1007715) (lf 1007715))) (node (node (lf 10537312389) (lf 1080949679992406044) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 999876090942701580) (lf 14832738461) (lf 14832738461)) (node (lf 140754267504860) (lf 8191327223218675843084) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 990878240020267148) (lf 1008892084881145884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778626117) (lf 1080992560946430010) (lf 6778626117) (lf 6778626117)) (node (lf 61029942616135) (lf 1130534359494672422) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227943) (lf 999881586957139990) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3457387) (lf 8560289140584953397286) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 819749694074175532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 693629111553441800) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837191354318982) (lf 1008911878707740736) (lf 1071964470836248644) (lf 927837191354318982)) (node (lf 132504104607919) (lf 123156845821996) (lf 132504104607919) (lf 132504104607919)) (node (lf 999917878962176150) (lf 9150666049822886068324) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1126035161941164210) (lf 828743704692031500) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416376981) (lf 7527091322972686172188) (lf 12416376981) (lf 12416376981)) (node (lf 4362575931) (lf 126456051843126) (lf 4362575931) (lf 4362575931)) (node (lf 1008928926440472734) (lf 137998775877654) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326211) (lf 6494019607249497178132) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 9150638988642703196188) (lf 12819095703) (lf 12819095703)) (node (lf 6912794691) (lf 8412670166292385923136) (lf 6912794691) (lf 6912794691)) (node (lf 9076870068535266394278) (lf 1130522265537675312) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 101165405093914) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1071957878195994672) (lf 1105927)) (node (lf 11879686315) (lf 94564040261676) (lf 11879686315) (lf 11879686315)) (node (lf 1728595) (lf 8634103163766457532500) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 828753600028393480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 1035945571099918422) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 100061598400566) (lf 1515699) (lf 1515699)) (node (lf 123709622509781) (lf 137997836353544) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 855760899175350284) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437539397651) (lf 1116978477548388380) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 963882476215304250) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589652184) (lf 1130500273828397082) (lf 140752589652184) (lf 140752589652184)) (node (lf 3326221) (lf 8191237155624174780436) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 1026920777309929512) (lf 1400995) (lf 1400995)) (node (lf 565257) (lf 8855446067257749012544) (lf 565257) (lf 565257)) (node (lf 8121032805) (lf 1130531062570352702) (lf 8121032805) (lf 8121032805)) (node (lf 3408193) (lf 93463186325536) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 117656804573195) (lf 972881985465417790) (lf 1155085)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 123159664394326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 8781442887394336833544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 15301640203) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1044909888595886088) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 8781442889593360089100) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236557) (lf 8412634117704157593628) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 117653784674362) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139264581) (lf 16844898336) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162395) (lf 7010555464011580047382) (lf 3162395) (lf 3162395))) (node (node (lf 56627600613411) (lf 954875276826345512) (lf 56627600613411) (lf 56627600613411)) (node (lf 113263389532354) (lf 8486457149184428113996) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030211084331) (lf 5460866824533992112136) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375445) (lf 107756837699616) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1044936279760633894) (lf 1106053)) (node (lf 57727112241161) (lf 1053967664244621352) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062962225558880396) (lf 8634103159368411021388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765))) (node (node (lf 647215) (lf 819749693805658119) (lf 999903577189695550) (lf 647215)) (node (lf 62125695672361) (lf 8634040091381441675308) (lf 62125695672361) (lf 62125695672361)) (node (lf 65427317907527) (lf 125359358771296) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 8781532959386884407304) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 7084324429206577840156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1053942375477100598) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 1130488178797658132) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248952545) (lf 675621312663830548) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214846487) (lf 10469720092) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 7822338327135587500096) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 1130511270018580522) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375401) (lf 8781623039076013375510) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 792726997603581994) (lf 4630618117)) (node (lf 128654538801323) (lf 7896026213243641315372) (lf 128654538801323) (lf 128654538801323)) (node (lf 16040714443) (lf 9150548947436481200212) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 8191047997842755108872) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1026932874287022156) (lf 999917870841004102) (lf 3288473613)) (node (lf 864788446912544912) (lf 8634112148975479734316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 131956831289446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8191029985643268849676) (lf 2023543) (lf 2023543))) (node (node (lf 14564139159) (lf 8264961085922410414108) (lf 14564139159) (lf 14564139159)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018337) (lf 138001058545686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 792714902975676436) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 819749693805658152) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 9150539929242110165056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 1130534360165761072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260721) (lf 7453367395972985421850) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3219847) (lf 8560172052492199690288) (lf 581639)) (node (lf 11879686285) (lf 1080958476085575724) (lf 11879686285) (lf 11879686285)) (node (lf 5839151123) (lf 8855491114249139077204) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 7453232278088559411208) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570256915) (lf 14362001419) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 1053942375476838454) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 138001058430984) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583272) (lf 972854491231813644) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 7896071240443822080028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935485086) (lf 1035940071326974010) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913024035) (lf 137999044624410) (lf 6913024035) (lf 6913024035)) (node (lf 3260687) (lf 1044916484390305812) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 116553870164008) (lf 12013854883) (lf 12013854883)) (node (lf 729097) (lf 8634103152771341254720) (lf 729097) (lf 729097)) (node (lf 66528037642281) (lf 1130525565414785092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 972874282441244704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 81000834017446539126980612) (lf 864776894657298439) (lf 972885284000301124) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8265060173910305767468) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 128657222615126) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314353) (lf 972878683709308936) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243039678521843730) (lf 1117024658043895920) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 1130485979237498892) (lf 6241869853) (lf 6241869853)) (node (lf 1007725) (lf 999900281742016524) (lf 1007725) (lf 1007725))) (node (node (lf 33537319477269) (lf 112160655638556) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750441873584) (lf 14362001466) (lf 140750441873584) (lf 140750441873584)) (node (lf 13134604257418583777378) (lf 138004279394336) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3375389) (lf 855785094336987158) (lf 3375389) (lf 3375389))) (node (node (lf 30239724199971) (lf 13690830888) (lf 30239724199971) (lf 30239724199971)) (node (lf 128656686538946) (lf 116561923440716) (lf 128656686538946) (lf 128656686538946)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 122052099489824) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 8560145025396877279270) (lf 1204359)) (node (lf 1333122667058085896) (lf 1080990361923141672) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1695823) (lf 8634112166567665778764) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 675614713043927048) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 8191327250706466537534) (lf 1433745)) (node (lf 62126769446953) (lf 1008900880974168108) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 128657893703776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 1044909887320539144) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 8486511180285328752694) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913153249393488019486) (lf 1130500273425743892) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3187075) (lf 693635711173345300) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 8412634137495366893632) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 1130525563669954602) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195179) (lf 84667093221402) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122437) (lf 3359091) (lf 7453340383171314171946) (lf 1122437)) (node (lf 33538393350187) (lf 8486322023603420708908) (lf 33538393350187) (lf 33538393350187)) (node (lf 925775) (lf 1080980466318393428) (lf 925775) (lf 925775)) (node (lf 62129856929871) (lf 101164196823048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 139273) (lf 1026937272333533268) (lf 1071978764487606342) (lf 139273)) (node (lf 1080969475564863632) (lf 128654404042796) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882133) (lf 136355146301546) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 7010456379322219577356) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139145) (lf 864776894657544220) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244527) (lf 105559156588602) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288929) (lf 1130514567211335702) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 882806691967041556) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 954857684640038952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 729159) (lf 8855401031261475225664) (lf 729159) (lf 729159)) (node (lf 57731273498665) (lf 138003206307928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522871) (lf 1044919782925189146) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1044931877553094704) (lf 1122313)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 136353669906516) (lf 14430134467) (lf 14430134467)) (node (lf 1080995317645164718) (lf 765686708141637640) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 7896071254737473241142) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 74775045652488) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185305) (lf 6494019602851450667020) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 87421711769747) (lf 8486367050803601473564) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356260897) (lf 13690830906) (lf 35738356260897) (lf 35738356260897)) (node (lf 15369789603) (lf 1130531060154433562) (lf 15369789603) (lf 15369789603)) (node (lf 3227925) (lf 693636810684973078) (lf 3227925) (lf 3227925))) (node (node (lf 1417379) (lf 918839882200645672) (lf 1417379) (lf 1417379)) (node (lf 58829040083011) (lf 8855491103254022799424) (lf 58829040083011) (lf 58829040083011)) (node (lf 136904835916005) (lf 138004279394374) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162443) (lf 12348604448) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552868493) (lf 1008892087498440732) (lf 127555697705030) (lf 112711552868493)) (node (lf 12819226795) (lf 8855355984270085161004) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 1080987063388209242) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837104) (lf 7231979435594699227144) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295408787) (lf 16643981323) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 765688910721662988) (lf 6241820749) (lf 6241820749)) (node (lf 761917) (lf 8191237151226128269324) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 8486457122796149047324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 1026943867054456890) (lf 14161584323) (lf 14161584323)) (node (lf 15638241507) (lf 138001058676774) (lf 15638241507) (lf 15638241507)) (node (lf 3178785) (lf 999900282413105174) (lf 3178785) (lf 3178785))) (node (node (lf 88859811120682653817520134) (lf 1080980466318344232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996941) (lf 117661435084876) (lf 5167996941) (lf 5167996941)) (node (lf 109412288167125515646877738) (lf 8559919828922833928200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359067) (lf 1044953867785797664) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 972868784883286054) (lf 1597587)) (node (lf 58827831894059) (lf 15704342568) (lf 58827831894059) (lf 58827831894059)) (node (lf 909391) (lf 128656551526476) (lf 909391) (lf 909391)) (node (lf 16175177963) (lf 675614715594063880) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 12214255623) (lf 909834881834991684) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 8412724198492798189612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653084887) (lf 9150621013826612281444) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056371) (lf 8191327221019652587528) (lf 2056371) (lf 2056371))) (node (node (lf 118209782145171) (lf 9150359765465805717532) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123160269340878) (lf 1130514567077117972) (lf 123160269340878) (lf 123160269340878)) (node (lf 3252619) (lf 81368558338068) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 125354795368476) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 9150503900445091135552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 855780694075883568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326251) (lf 7231889373497756303386) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 101166881488944) (lf 13221601413)) (node (lf 11068532865974057410602) (lf 864785690750566444) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 925793) (lf 8634085149367948017748) (lf 925793) (lf 925793)) (node (lf 110620845065368920025317422) (lf 909801896485847048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 14227767307) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 864791188308705334) (lf 1466531) (lf 1466531)) (node (lf 6510288981) (lf 1130480481410842632) (lf 6510288981) (lf 6510288981)) (node (lf 16712130775) (lf 7969687071156861091852) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878684649324680) (lf 85767947239452) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732417495893935505438) (lf 1080969471201902650) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958095064) (lf 1130534358420930582) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195149) (lf 1044936278552674324) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 1116987273641295912) (lf 3422871587) (lf 3422871587)) (node (lf 5973270537) (lf 12885639232) (lf 5973270537) (lf 5973270537)) (node (lf 7047274537) (lf 138001460543550) (lf 7047274537) (lf 7047274537)) (node (lf 3244351) (lf 91264163037216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3383707) (lf 8781623053369664536624) (lf 106507)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 8412724221582542372950) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584210993) (lf 7231916385199915925512) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 105565330604086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1130514566271811592) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058410315055288) (lf 828759097855049740) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10470252690) (lf 7822338307344378200092) (lf 10470252690) (lf 10470252690)) (node (lf 1441187619047702560) (lf 1026937269984591930) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15772442819) (lf 138000520839200) (lf 15772442819) (lf 15772442819)) (node (lf 3227927) (lf 8560036930209727168534) (lf 3227927) (lf 3227927))) (node (node (lf 1876101) (lf 1035933474257109032) (lf 1876101) (lf 1876101)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 1130531063375659082) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457357) (lf 882809985133166624) (lf 3457357) (lf 3457357)))) (node (node (node (lf 774704907479523460) (lf 116557292929064) (lf 1071975470918910040) (lf 774704907479523460)) (node (lf 16040583343) (lf 954857685043019820) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 1053968763756265562) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958547) (lf 8191210127429340741640) (lf 958547) (lf 958547))) (node (node (lf 14295474325) (lf 918820090991149084) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 963870381855916086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 138001058463756) (lf 15101305037) (lf 15101305037)) (node (lf 2056413) (lf 1044912086343794700) (lf 2056413) (lf 2056413))) (node (node (lf 121506572181645) (lf 8265105201110486532124) (lf 121506572181645) (lf 121506572181645)) (node (lf 1017928978064244931) (lf 1053967664244621370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15638241477) (lf 1130514568285077542) (lf 15638241477) (lf 15638241477)) (node (lf 3326241) (lf 7969849206241004863510) (lf 3326241) (lf 3326241))) (node (node (lf 127005875364007) (lf 1008923970718318632) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 1080976068271882316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234498250) (lf 666607513789169672) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490139) (lf 8560054953404329705510) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109c6be523d834e0b941a9523b81a645ea01dc095007533b691d923d19da0594678523d82da059c687523b9a2235040b58cf2a4730c4c185834aa46f0b2c66052359ad2063c69b51b9a3720d4a909d2131a4a06346935233831635740c6818f1a8a45dc6955231821e03340638d0ea45f088c916c091234e1e5a8c7c303231d46e6180834ea3631bb40de91b12372287a915c2770dda08bc1198235037646c2914d1cb22f1489e41e8786a44b1dec911c83d0e6d483e026820b241d474e05c8d5a8e3f1c7c8e95221809602448e68114a43f02f4048521d90be1ee290dc375082948660518352a42f02e405a8cc6a42b1bb45ec5213831e06546a047ab8f2e1eac14e52118dda2caa907c02900b148366bf85911ba5482e427873ea2e745cc14e5209859e45e2903cd430b22353a877c6910df243bc41b5205807a01fa901d1f723f11e16031804d037a479c11187852403213c3cb51cba3961e1a8ffc04d23cd47f63a4884d0e7947ee01f8082a3f300cc03f51f78dfe47d60928182a3e71bfc0198035030d47c621284291ba51ca604887290ea547be3a68090a3db092c11751eb809a013c6be51e9837608ca8f3c1bd03e947966d191e38b2247861b983aea3bf1bec34f869305f60dbc1a551dd86e6476e24883aea3b3007411951d784ee08ca8eac4291b45474e3af810ea3a3033439151cf80b2000c087429f853e02428e4c6fd0df619dc32f8aba8f57213c3d551bd84f6015417191629b3b09ec02a81c5237a09ec8c386fb2392062c0d581a703460dbc1a582cf1b3946fe8e680908e471c8c04851b7907a1d7a6ced1b7238a367412f8d2f1ac2352402580cd0172043c8df91cd8ebe472e41e874c8e471c8c3a751c984f61bec1a6429f8ea20a7c392c7250f61471e0278d34a38b01840318d44a38721343ad5199809646628e0c05922df02448b78732a37f34bc6dc804b085602428dec2e3040146ee37d8095069946e610e89d4a36f1bb40e68232a36b0d540d951b386c60b8c1a547238e461d8408751b184b6013404891750e9a0d5438f834b0f0e0b3c0f951af909a1e0a8d6c84f0ed146ae37e86ed04aa09dc8d4c1c70465469e427874a8e2f1c5c8d2c77703691c6e066804b0e35457e37d915ea3470d3c0538355082e46860d98091233f45bc3bb519d8df60d2c1a9827106dd45a634f869300a6015417d9168a33702541575199819a024438dc7490e961d3438b871b0e3e1ddc3b4875f036a05442868110a2f7068c0b04437841602e48bd804d03661ddc3be87170e461d243d78091086e0a828cbc04d0416043c0f991958ec2464e4158788a323043c02c875b109a1cca8c7c30d069546360d9918b81d61de48c4c84f0ea9461e8c3830d1b79461e1a583031b7946163769128a3071c943c551818f1602443928750a2ff1d048bec71f0eae03aa8bdc18b031a063c6ac91771a7d45e60de81f2a2ef03640b05175853645ce04891718f5245be4268748a2db058c0b281671a46342c01dc03b00fd45ae2138dd8a2d3026c04e8352a2cf025404b8352a2cb015413d9163838a08028b0c3050db920ce02a827b038a080a396c72d1065457e04b80c3069b0dbc1a7434b869a02841a547b78dda09fc32c80a3069d1cc6281847883a31cc43db41cf839e0744353472f8e5e21228aec7c506bd456e08e82faa2b31ac42dd86cca2af05240ba5139a2721ee2395c8430e561f241ae46b78d6e0eb424b5155857a0b328a9c6c122a30c1436f51438d821c3418486dea26f1c2489b41c98392008a264c4510992450a8a7c35f05ba45363e287b390be1eca8a5c311059945260d7835ea28f114426591458a0a450e07f847aa2830c3408282cc8da31aa4368513f8d7e134438687f7861e1b7a3f5c8450fd51dbe3fb885f0edd44f63f3913b90be1fda89cc85f107d44de2ec86daa26b1f9c3f8c85f0fe144ce15682a7014d199e3338706a26309dc115512f8df2215c39588170add20364218845101944b635684b50892118a895c011003e0e72894c1c704ee08b2893d11d07723a4a892c70b0dc5448e3c1884d0f51448604a911f8132149288ec3cd076e3a5a88dc7d3223320ac3b051178df2205c4228856839307240e586a6a22b10b41f751138d7e147a888c6710cf609cc21880a6a21f13fc208510d8e1a1b8a885c6bd0dc1442620c8444a20f0ddc1bc82c90d4d441627f8414a2071bb45c4510180a2030c02e50ff80a2017287ec0f503ae008a256c2730cad129e2568697094d148e66f84df19c5147e29180a30a3d43ee22b845921ed43e637c835d10a621543e350f783be076401150f58a0e1c1a879c4e121e31be43fb90ef90be2142876c279045d43ae0e6822aa1d31aa4367856f21cf210440ac8551029439611f90e38df21e9441a8858a1c318c486fc4ff0e0d437637484ed07b2139286dc0d701c2060a86cc70b0616435e26b86dea1ab03840ad4c638d421a5c2d585a504fa0802620d0d5188212dc63150d58976130461650d38d52174c26286d2a1a31aa435a86d0a19f2eb41968a86a19b114c22a8022a197432c3078a1ca19707744de50c98c6e18e4048431f8dd60ae419a8327063d08260e682750411431e27486e90a1a113427050c5897a13145d950c3897a131458050c18522185411f50bf83da084a366c6a90d99302e21d843f1815) (ReplayFast.packedGroup 6 0x6940c580a301420124968820b1b52357c96092cf25954b46686818b25a2099c8c852e181421bb48bc81f3239f47a46ae51918092473c403878b03e6002c0029190a39f012439d8763239d4b7e215916a9bc7378c686917703461a7c34981e305fe27228e5d1cb03f14b46686917703461a7c34981e305fe069402492491ac6371405980590e724b3e41592dd1625378e0a292850346083c9678de325b2371a6f1c0a1012a4b3c15a820f016e34348bb81a30d3e1a4c0f182ff028a4a140d2818b0146012496892cb10562c4c6f1927b25bd378e0d28d6f25ba37943358de29adf35bc3358d70a5bf012405b8145250a0284051818b034a34348bb81a30d3e1a4c0f182ff25a24b2c41581bd00c61bfc37e86ed0bde4b7c90d8ddca5bf099c686917703461a7c34981e305fe062c024842b01222c4c3a6883d0f0e07ec2c88d6725bb1df43b0818b0092043c08980c50a1a057c0b181b4a5a31bfc37d92dd25b54b3e05b8d0d22ee068c34f869303c60bfc1aa92cf25a24b6c0d286ff0df64b769448d970a8614c458f52dba5123572968c2671a1a051494281a50316028c0508049259620ac3e08340a3b7062c02491daa59f34340a29285034a068c0c580a3014201246b180b325123634965882b0ec21df48edc10f036603149684d0d828a4a140d281a30316028c05080490dda343416a92cf1ac63714105820f03d207b40598da11b8e4a246c6806325b20d5496d86551b9210ac2f780911b821d341f7883d1b7e0dc43e891daa5b719ac6e4842b0a62467e048919f03714b669448d8d0146025405086ff0dfa1bb415a927b0cd637242f78dc124370fac90d83ee9a1b051494281a322ee012437d8d271a6202cc1338d0d06da46d4105835911524b5e8bb8d27034634c41ac81a51a764b4c0c59175046a4934695821d168534368bb87bd19de009c0d28d3b25a6068c69882671a4e02cc0c5804901424b54048874b109e1c643a4884d0eee1ccc39e8145250a025402c81e507ae057c0b181b300d60d5411a82ae87af45dc69380a30dda007c06280d307de00346868d3707ae05b403647bda2ee069469d92d3034634c41338d270166062c02480a125aa02443a4884d0eee05ec3de9204a5ab018c02f8d2b256e33ba969c4271a694b3e0d180a100921bb416a92491ac602cc02c87330e6a213442787490eb61cfc967808b04b609846d08d8d249a4adc11982351a02007403592d182c6057a967c1a3034a37140c58049259e346c0638111092236fa967c1a31ac602cc0d28dc5031601240bd8d0100be4b3620e8090a36b368416a8d2c8f7b058c8bb818b1a4e46d43de52cb84c206f403186ed0e9e1e2404881fb0b0a18f432c916b1bc94b26138924ea58f053c94f92c5a36e1daa92ad2551679469e0068091234e1c623cec8070f394b0e3358652a5831bb48d48d8885cb0b943fc52bf84e6196295ed2bd1ab14a260e39288a57b0c6c6cd52bb87de36923eac7c30fa94ae61b1866b05694ade3768249045d4ad63768417083e361c13992b38cd619528fed1fd01214ac63a58090a55f09cc33847558eaa03aa956c0b31ab54aae06480c71a8645dc69452a99b120c6c6d052a7a4e60d82952c0c1055d4a8e0b1816719ff481467f52898dda4a22912d22503654a8618d814ea53f0334087529d8636088294dc4e9089a1434271529980aa440a94bc1a304e20d3a94ac21325271e4c42351c9a3920242948c64b0df61bf4338528f8dfe09bc1578095018205740b080d303114a36196828b06c14a2e145828f17ad4a261368232a50f1bb492f52858f6a49e402b8303247745dc34f8693027248ec17c47bb90aa1eea941c0490166063c0d9810f250346dc3bd527f90561e6a93ec6ff0df6151c28f527b8182093c15752798f6a0c0c6a452778dfe060c37689a719da4816060824f240949ce42187c88e531ca43f2525f839a09d411947b58f6a1bec92a925b0666497a938c26f040149b636792618df2210442a88528f2720d43c95211802200cc0c4815ea39320ac3a7472f8e5e1fba881c26f22c5203640685388f7b1bfc05080950f7a0aba3fcc36306951ed63da91028f8b1a7c8e447bd849e06223dcc8550ff11ed63da86ed17b20c3434f92611b611ed693686e506aa0c9c1a58cbb1b62484415c83210f721ef442f88450f8a20fc3da9271062249ca93ac29706b949ce3768cb6a4e31ad436782db041a0d72937d1b70f3149b63768a1ea2bb1ee442f915c90872114421526b8ea20242934cd4b22ee34c2933c0e5059949968bb8d488fd321543f4526381fa0b32930c2cd2476352292fc30d06d549761198d8ca4ab0d5492a9102a4b71bb492a8b3ca4b30134376917903e647a46a2525786c6352292ac6ed24220cd45ec52538df61bf433b52519b8210946e4524d8dda4932927c1a306a54936118822f003a02840b05231a4623492925c5b321d145de0d09176a493009c0148d011a3605ee069817b02bd1d563aa884f0e69472691d82cc9a5f35142f78d50869b0d346979186a2bf02548af4d2f850247221a6d18f05021bec13f8d2f0699148e2918cc4a48f1bec37e86ed086219ec32a4d2fa31e461414086fb0316068c0d381ab238a0dbc1a582cf14d236cc6dc89c1084e0a2414a8d2f1a921244922c0cd2441490e12c825b1ae549062188524a47f)) (q (ReplayFast.packedGroup 6 0x18401580b30316028402486ed02ce06cc3de877d063620ac6b98743045e08d4013806a8f7b03340308d81029d00ae1aa802b059e0d2c92487bca4bb028437681bb037a4972924c2d524370eec6df4d818ed61da441e884f0ebe1de408881b5090614ac28f47bd86aa00ac167834b01660f5c0c580490dfe350c6bc8061019a0cd46bb87bd02c6060c0a780ff026a1dac3b48b651b0220f4427875f0ef2044425981b48f7b0f5c6a186ff0df625240b281af1a262df409a854680570d5405983d70316012401581f71a86018494f875b0ec22134415873d0e661d3c3de809101660254024921b00b200940138cf5240a01fc6ba824b2485486e1eb8d4300c20d54059809501420a246ba9205055e33d411a88c3804e49223dec0a301421a6c34986ed083e48fc6c38d830cb206ac6bc83591aea4ad42d541f781660f5c0c580a3012a028437f86fd0dda1ef431e81f71a8e4a149448d4504c2464410782b51aae19ac6ac921b1a5d07de0c5863d01660124030929f0ec220ac3a7878903ee476a31ec0b30416096c8c841f78092062c94f876110561e243ad884d0e661cf43de80b30146028437688c30c7a464402c8269000a477c0fb928f8b0a196231ec0b3012a0284024820f055e0ad411a928f0c7a09a48ef866b25123662947c06101421bb40dd8005046633e4924c16700d518f63a78061031602443c480a301421bb40fd85850cb2477c31e8c87171205244d451dfa512366a461c04903164a7c3b0882b0f361e243a780610166028c04a80a10dda06f4130809103f616141578659046a088c11092cb0c7a0c6c0d58dc88f7b02cc0c580a100921ef4030929f0eb61d84426882b0e661d3c3c488c3041649ec8edc18b0146028437692c1037a098404881fb23aa161432c8dae80570d541eb86ff030a1cfc3de80610dfe0f5c0c2804903161ef494f875b109a1ccc3b0882b0f12230c105875f107a1dac0668163014200ac0a8814f09be458c9608da9043606ac9545163814249ea461c0b30316028c05080490dda464402c825b04c209a400292c103ee4adc2c286591b351ef605983d7031602843de919104b609846a392b71a891ef61eb80a10416230a015c16301660f5c0c58049005620ac3b0877d253e044c0da84830a56147c6a784911aa900ae37f83d7030a058c059810d0316028402487390056016410588c30f7a033496348c3a4f6351a015c7890e9e1bfc1eb81850166062c05180a100921bb401588c307d6101403e8dcb045e106c6c782610121230e00280a122c6082c46151638166062c05180a100921bb48c881f704ce09a42c28dc10cb2461a3dec6ff07ae06140c180a10092016410587bd118749ec6d247bd8146028437683eb00fa49ec11782cb23be4aa239fc3bb1af90f5e0c580a301421a7c34986ed22ee068c0d283d70f7a4b5c39f82ff255a35e46c18d5b259e458c6b9924d046608d400e802102be0fbc0b18d7f00ca230c1ac8b131aea4b7495b882b19ea1d0c03548c3a59e4ab40d992830efa4aac4158d130e8605ec0358cf48e7f1ef40d29177250e476c3e9841d0e7d1f4e37f86930df61a740318d5d1b22124425785430a62230a39fd1db0f7a06948bb873f250e357437f86930df61a742a184af1b2214c42488c668e7f02dc96b87bd0346062c024873f000649240878263237d1cfe05b91db25ae1ef40d1818b0146028404d80490dda1cfc0af801d003e03141f7810f0ec220ac3a787d30122098c1018dc10b0a47746df473f80ae4a3c96881a3251e4ba40b191db25ae0514942818b009202443a792e310561cfc3e08239043a0d0c6d052e984c609646d0528fa3b61ef40a29285034a068c8bb818b00921bfc34986fb0d3a4a3c05b92e30122098c10f8d630a8612bc6df92e78a6212445b452e3a5ae1ef40d191770316012434f86930e9a1d3c41e882b0ebe043c06392e325ba2c4c972c30305f14b8e679817b1a214a3e0b181a30dfe1bec03381890e7e08d494782cb06d51cfe05591db25ae1ef40d1818b009201ac3a0873f107a213c3af874b0226024424882631b7d476e94392d70f7a06940d1818b012a02840248dc51ada365c059806304c64b8c04887490e9a213441e873d0eee1d7c8ed810f06aa0d640628003018e36a40af8d21055e058c0bd823500d63422971c1a50836375296bc3d7034a0b3c96b8d0d1b054b5e1eb80a10dda34cc8b192d5a35235ca8b1c3d7247e1ef40d18d79255a0514942818b0146028402486ed00c6098c048874d107a1f448b18d7f0bde361c32c858523ba35f2967c027005233d40bd8d12a2c70f5c05186ed07de35f41ba83b51af5378e1358d9a9a670b3c686c0a10136458a3dec3d7028a4a148bb8d29250e34ac44e8d370bde1ef469f489d81461bb41f78d3506ea0ed469947bd8e3234f41e08d348e33028c05086ed0b3e19621ebc145250a06940d1917703160284024869f0d26078c17f8d0d1bc6349c6988d3b0166099c969889d25aa1ef40488cef0e921d2c013884d109e1cf438c92891a5606f41eb815f02c601ac10e8ad0a3d30284376917903e647a4695489da2ee068c6f18d3104ce349c0598d0d0d3e1a4c0f182ff028a4a1402486fb06da34b41058359113a4b5a6f1c0571bc64b3c968c0b3242e357a967cde31a1a45dc0d1869f0d26078c17f8145250a) (ReplayFast.packedGroup 6 0x79600081a91a5206ac6988d270d26028c050869b0dda07941ac8d2d086e34fc3a2c6590f36195221bc29b07ae349403082670166062c02484370f16201c3a8863b883e024221bc26703e60cd44ea41e5800206a4694829b035634c413380a30142012437681e503ea161432c8d3f0b2234d214dc0a10dda06ec0de82331a5507960248001035206ac69883d71a4a34a469380b303ca0184133869f0d260bfc0c580a301421bec376878b0f06201c42687510f520a6c8da836d0542496c32d90c90caa34fa14dc1a900020f5c6928d29035634c4133818b0f16201c3c3883d0f7e1d1414d8d2b06360cfa14dc3d7035234940308d2701660284376822f256e08d44618cee83cb0184133818b0146028437691e90f161e1c403883d0ea21efc048833d063634ac119802107de106469b400183160284024869f0d26043400081e5086e18ec199826705aa0bfc3d787b1107202ac14d92e119e61e1c95b883d1aba1efc924483983160b5413387af23211ef62148d6685370b543d787b106661bec1b6829a8c7b18f40fc47b184ce0f5c0c580a124b21e1c41e87bf06811ebe1eb8d4104160b546af92db06362b4231dc0010c76358a3d6c0a30dda028432a86590d361a4c3cdc66b0b551d8e1348049016a02443a4874d109a20f43d48787054207d431a92148e7f096c05180a10dda196432a85850cb607d431ed123054118ee05080010e7e35b421b81e507ae028c3768d410c7a18ec3b1825b04c209a46af8d5d1ae2461415486548ec70f5c6a080610316028c05080490dda35841b18d5f016a1d8c6b886590caa161432d82a10f5a20f43c381f523ce473a3c4c2331ab91d8e6af842b245646c46ae463d87ae3504030818b012a0284024820b041e35846af92db0ff20d8c3b1443780020f5c21b873f0c7a350239fc1ab1ac518f6030843706aa0794000818b012a02840248d6d0c7a082c107873f0696357c96d8763859e0ad405b82611ade10ac8e8473f83160254050804924ba36846e382af056a4a2493d866b25b208d46c68d011b920984055842b245d18f6050810d000210dc6b6835503ca028c37f869f0d261bf4376863b05fe18f439f825b04c246d46c68233256e008468083ef082237041fb84df13d11cfe92e80610316028c05080490dda02dc20e80910e9a20f43c381f50b0a19646e485911b7d1cde085847e8e37215441c86908c7b49740c580490e3618f40f9471b8146028437f86fd0dda096c1308da11b1a08cc95b80211a020fbc2088dc107ee271231dc0cd03ca000405080490dfe1bf41a582cf0c7635a426f871b04b609846af8d5d256e33cc20883f713d11c6e024818b25c218f63c588070ec64a7a31dc18b0146028437683ef1ace00842488233022a35743b08261232645e221bc35503ca00041eb8d410537018416a8267031602540508049253e1d8441587890f364b841058d5f25b60abc0de831b046a08820fbc83d0ebe4a7a0f2c0011ab500ee589833516e900ae05080258dda46a2001c531037100063de802b0e7e06ac05983d70316028c02486ed03ee18f401d877b0efa20f4415871d0e6e1d7c3c3874f0f5e000402c820b03d207946a38da900c20334048800d08460dc495d40018166062c024800100060444012820b03d24b346d44025804a36a42488da2804b009c0028001004a02cc0c580a301420124376825b05360a8404881f502c6196c31d8655086d00ee31e81ab0166062c02481b90366058c01d875b0ec2213441587330f521d3c3c487b100b200940008005004e1c6c14dc18b0146025405086ed04b60a6c150809103ea08d432d863b00fe195468547b18356082c38dc5311b5100ee0c580b3036606e437d81f7059e0d2c31e836f03560f5c01d820b1a8e36a40b2852f1a2e04d46d3403b831602cc0d981b90df607dc167834b0c7a0dbc0d583d700922c3c03080cd007604443d8871b100e36a43a8825b086a0242587cd550e36044406382cb1a1d00ee0b181ab031603340b2816702221c6c6d48d091a42096c14d823500751c6e2868a068c7b07dc16781ab0ff236e41eb8d4900c202cc0c5804925124a8c6c5871b04c24b320fbc1ab01660f5c0c580a30142012431e8b0f250a351c9448d45259620ac3be8d4903660d8c0b181f6961f062c31e80b300920184066929f25061d840b18167105607dc3a7878923b60d8c67f47bd80560f5c0c587bd1a2618f45878d4b1b420334941816302ce48146804b0f83161ef4689863d005602cc05080490df61bb41339191041e2c3c1178b11019a4a7c941875f02c6059c41e81f70f7e0db419e831b240a33e2588c3d70dda028411791c5031602540248d471aae351415981bd0cd6356420f8091240e1d3491381fa961f344c0c587bd0c7a043434f869305fe00ac1eb80a301421bfc34d86ed161e351c127818503ee0aa432a8d59240e16bc5934b0f831602cc13380a30142012437d86ed00c2033494f92830ec21d7c0b1882b107a07dc3a787bf06da0aa4048833d0caa0c6c0a491df161e18dc5884d138f7a04341eb81ad0056062c0248d431af2033494f92ab25061d7c67a816302ca20f468987bf0076092c6b9826324930c6c19e47bd821a0f5c0d692491a8635e43de81651a260b2c6bb47bd87ae350c059818b0142012437687bd06364b52955c3d71a86))) (q (q (ReplayFast.packedGroup 6 0x62c02481a71b7e0c6c131809119fe1d2c42787690f2e053c0058221046a0f5c0009287238a062c02480910e9e20ac3e081e5012a02844e2833e9a1b10746ea4cff80024a1c1dd8d91034e36fc13183d7238a062c02480910e9e20ac3e08dbf04c60c6c19f8d670dfe1bec0b281af16fa150409781291a312c466ae81651a292c3e024811093d3028c04a86ed07d6020468284df1a1127161aa82ae91874a143dfcd2f1ab11e0e26f898e8e33098c6f1433d859e080214dc4df16e9079600081e5053636846ce87191b5a0f046d1429b8002079405180a10df61bf4376833d23aa0a6c6d743418bde2e2219ec3d700024a1c8e281e51b12098c0c5804901221d3c41587c10e9a20f43af83d703ca351c000818b0146028404d8049067a36a40d48d2d019a34cc087433da50e3624131831b0dda2dd41a184df059e36941f780210401079600080a301421bec37e86ed03ca0a6e14d865485cf0c6c5a141e583ca35c41eb800103ca3674943802b1ac635743de8d4106360f5c0009287238a062c02480910e9e20ac3e08d33068507de248922083cb000494380a301421bb43c186551b3a00ac0f283591b9236c40e2800107ae352c94391c50316028404d804904020b3c1738dbf1a6210a48e841e58f06000405186ed014219546ce86fb06da230c943802b03ca0d040e28001250e0f5c95e8d590316028404d8049040236f416782e7067a34fc0fb87be8683000468683d700024a1c8e2818b00922714048874f10561f04167834083cb0f5c0009287238a062c0248d4b1b9207944e2c6ed0c6e2f62481c28f05222792461c001250e028c37680a10f0619546ce802b0df60db45ee83591b92107c1ac83d71a96000494391c5031601240f2c0910e9a079441e8d0d1a621d7c167929e8f071bec37e87830ced1ec68f88dd9084237823c4c16706b225723c1c0010df61bf414d473f8e9202422f3c359063628fa14dc7190cf507966d882e71a1900ae974825d1b1900061eb818b0146028402486ff0df61bb40f2829b034e00ac32a865b0bce00046a18d5b1af2360c91f806101661cfc1b68d7506b20a7c11a822f1ae6150c18d853116711cfe000802b0f060f446c2400181421bb401581e5009200043c48d6d01661ec43d68da906b21cfc0dd81bd0466365a3c4c5e701460284376802b0cb216141eb818b00921ec43c48d4101661e2c44e8233004206ec1f7843700ca354244ed1c51a8a06f421b478b884e353a3c4c7b10bce028c05086ed005619642c2818b009201843c58789016e10dc2138d668f13028437681bb037a1e223c5c0b300c21ec400085e701461bb4050802b0caa196c0c580490f5a22743c5809106b245c4150489d81421bb42138da306b21cfc0dd81bd046636423d8c20b0f1700ac3d687638776368a000c5e701460284376802b0cb2161414d81a703ca00040c5804924d2358c92e8dc500c202cc20e84370416083c6d087831b8d179e050802b0536069c0f2800107ae1bfc37d876304ce096c13092691ac637146c68da10f064adc6e381851a02150c10785e68ec70a6c0d38d7904c609746b992891ae9179e0b38531120500ae14d81a70056145628a826904d635e228acd8704ce3722015c0b70536069c0f280a10dda00ac6c38d711b92379428a91a91b3514561eb8d5900c2062c024916b01221d2c42787970ed2028c04a86ed063606f4110823522da054c26f8de107de37641ba842b876a3742015c0b70536069c0f283d70856360c6e28d550056365c18d85150852375228ac02b1b2e06f41eb8d5500c2062c05180490dda02443a5884f0f2e089c2f78ddd07de37541ba83b51b9d10ae05b829b034e1bec28a836d0bce1ec43c5842b1ab635e46bf87631ae920e61ac8bbe8857028441c842b04164b0241cc6fb034e0db405086ed0376497411992c11aba364c3b1c35909be2efa215c42b0316012403080910e9a20f43c386fb034e0db421b81f30b220b3c6df88390ec635a426f803a90731d8c1ac883900751d8e030842b177e1d8c41cc4df1b491ec637d829b034e0db421583d7031602843768d431a9635046a38d4504160d6411988a903761d8a2f3c6fb0536069c28a836d08560f5c0c580630bce350c6a58d411a8e06f410583590ec514561eb80a30dda145494292891a5e0fbc6a78375076a353228ac5e725b610ac05b818b0092018404885e70f161d3c41588050e92213439e80a10dda145426f8d93045e4adc11a88c31a0914560c585310a291ebe6c984df19011e2e05180a10dda0fbc01083750466363c1da8d908bcf179c1dd8d668bcf079414d86fb0dfe150c0d3921b06360d5e2988b7c85af1b94376831b067e2dd41a18b8906ae137c26e84db0bda179c6bf8cbd05a30b5c16890ee8537000405086ed053646a46954437a30207d214dc00103ca34ec9698d2905360f5c69280610316028c05080490dda098421b8d3f0cb216143d781f50f16201c3a880b701211ebe105820f1a5a1e0c69e44378002079469d83d71a4a1bb444e8d3709be17bc64341e580020f5c34f8693035606a417f8d311a4a34a40f2820b1a5a4a24695831b086e07b45684437800206a469481e5041634b41078d3d0f060f5c69281ab1a624a24695831b086e2e123cdc69b0d261bb42d78b828f07028c05086ed256510de34d86930b5d) (ReplayFast.packedGroup 6 0x16146d18d7d041618f2215c6fb0dfa1bb42154de3828a06349098d631baf0bbc1a94dd18dda0fba69ec2d700ee1bec37e84310b1a0eec6df8d3d1b4619dc6ce865f1afa082c5114d3d8002029416b83bb1a79373e12f82691ae90b5e05b82d69b9b0b546e5c5ef159d372602a826f014d36f637d86fd0dda107c2158dd89ac30efc1da8dcc85af01dc16b842d0dda358216bc2d70836374c20c82d6938b0d6459e42d785ae0eec4e281e51ba527161dd807709ba37646de89c51ba536f6376827d0cb235ec2cf92469af709bc37686550cd60f446eb49c580ee000426e85250a560b5c1318061032e0124048874b109e1e5c3a4884d0fc60c6c3768d7d037a089c1ec8dd9138a35ec3288d818cb644226bdc0490b0a10dc1058da2938b09cc4e2414d832e01840a649c5809202443a4884d0fc6000426e85250a561bb4884865b0caa376226ec4311bb110ae13e86550cb2167c33d42d7832e01dc03084dd05ae0f5c68c841b13890f5e20d8d9085af0004216852909061bb41f7837506e20084199804907ae4a1c68c82330a2a09b4048874d107a1f442158d7b05ae35f26bdc049075e0ed42c88d7a89bb360420f84dd1b020f5c94483bb032e01846be826b0092024416bc749109a1ea43768da304160b5c135865f0539360603b8d81077637626c7c0a523d9360626e858f1b0a363c6c04dad84160b548c84d8f883610646e94d8584ba099c6ba4d818b1e10c40cb806100921bb4048874d107a1e1c1dd8d910e8b190c13c928e8c8701243768d7d1b22368c13c8233041606ec0fa458f88620d5e34d86930dda09cc3a2414d819a0b54910407780ee05321a1c59117050cfe13692b685af08d411bc1c7046101de05b82d700ee08dc19f83431b3a486a1a1c07725be0b5c11b833f0b1a0d0c37f86fb06ad0d0e030819904ca052413780490c86024219fc19900c20c6c05b826306860cfc37d86fd0cee2e2c32f8762867f4b7c131804901221d3c41587c10df61bf46d78677067e2e2c14b89d486874b7c02480910e9e20ac3e08343059e4a6211bc2370b1e1bb40528d608b1f02dc03b92df05ae163c2c686ff0df636041abc3bb1ace150c1ab4d8180c206641328049012205243214d3d9b7e0d3c65ec3631b65190e3a4884d0eee00041dd86430a62359a3a8c2cf06a5190e6df834f06aa06dc6b3458f80ee0b5c0cc80610636098c05b92df009202443a7882b0f82163c1a1464186ea030420a458f8d261a6c2d78b85077635f40f689d48b1b461c6e442d789ba0b5a26dc56303c10b5e11b86ed09b602941f7802107ae09b411880770d261bb411b869b0b5e0fbc1ba83eb08561bfc37d86fd0dda105433b807d05ae05245c48b850c6a2e2a16bc6ed05ad10ae2158dd889bb4a1c1eb44db8dda46a41eb4315804e01ba16bc9ab135218d44d142d19bc21a6c3498314846f01dc26f84db09ba4b7c0cc8061009202dc11b825701221d3c41587c105a2364c16b8dc104f609c46bf8da50633082c8d842d789be378437d86fd06360b5c1378d3c85af137c16b8de0862b16bc9068b8485a34b7c0308199016e012412b80910ea2201c4168de1197a1b9437d86fd04ee4a1c1368dc11afe19dc6d2865f041619045c5864322e60c6418a858f0b1a183c877423789be02dc03b8de109b6137496f819900c2000402480251b260994048874b0e9a1d3c427883d10561e5c3af87870f820b442f68dc106a60b3c11b45ed863617b269ec6771b4a197c5c545ed8dfe1bec2a183571ad10b4613280011afe0b446e08353069e0b3c69e42d19afe06f41328cbd03320184372831b0442089c19f83430c1e0cb42f682d09a7b01248bc820b1b6a0d8c6d242d78332099426f82d71ad108de177929f035901de03b814d8776375203bc07704fe486c03b827d04e6095c05284db09ba137c0cc814d00c21bb469e82371ac30fbc1ba83bb078e372a11bc0490dca1bb465e8da51afe02dc20e81bd0416024421b87490e961d342c2884d109e20f432887a90f2e1e1c32d829d044e07cc30782370a9a0b4269ec07704f20f5a699c00106a60b3c37d86fd0cf636942cf82591afe06f48cb4d21a2660d8c8b4407780021bfc37d86fd0dda348421783eb07de195432c8021003600541ba8077014d34be68282550bcf08e42f3407780ee1052690c4df0776374a1ebc3bb1b2105360a4814d1a5e3484699827f07ae3712699cd3b00020f5c6e28353069e0b3c1aa92831ad934866908d3304fe486a699c6fd0dda34cc21783eb0dfe0fbc1ba8415002a006c01080010df6195432c80a700ef01dc060867b0baa0782699cd2109be34bc0a68149000206b46e0827f06a60d3c1678355250635a2697cd2f07ae371413f923d1b710f5e376831b07ae365a697c0531a420eec6df827f00020d3c91e84df0dda34bc21780a70caa0ab48dd4d2f9b8209fc91e8db49a431bb418d83bb07ae364268cc6ed1a2709e41198021085e0fba1ebc2792351000605b83d7077600046a74d0f86362dd23a9c7530121079618d86ed068106b669d84df1a6d00060d681e5035206ac1dd83d700024a1c8e2818b0092359c69a8d0f019a3602687cd351b2236fc06692a0938b107c6ec41e582c60eec0f28d6702ce481468141ad938a079400083d7035a46cc67fc3bb1b65271600083bb1a1a4a1c6c883d7238a)) (q (ReplayFast.packedGroup 6 0x461c02480910e9221343998d150bde0c646bf4d7d80020584062801d02ba058c8bb800500921bb41a7835304660d54167871900c602443a4874d109a20f43bb875f0366043c6934d619a9a01dc6a38d511a86106410580771aa20194002800100920244915874d0e3e351441e827f0f0e48241a94d4d800a01dc000869f0d2609c41a7835306c6499417d4005800a486a3d4c431085513762108dbe867b01243a6883d0ebe0cf4087400589ba01dc00080051afa4a1c0158cff0f521bb403b800100921a4c37d86fd0d3a0eec6ec8da31a9e364405a917702c2018c00f83ef07da105c21683f1012219dc6ea84af0e92197c8e5884d18e21f8c286844499ff10bc21547a998fe10b42948dd11b660dd48bb84a11ac2353a0fcc491160d00ee03b8001085e374400f837502c235341da8d4e800b0eec6e98cff000a0eec03b9285250e37642f78d90800b0eec8e69177000a066c69a400589ba33fc1dd8515239a35ec8bb80052362368a002ccff0a2a13741dd91cd22ee1a7c34982ff23aa1064926823500ca00040b080c502ba058c6bd9177009202443a4874d109a20f439e875f239e464400292cf00d6092c67a400580ca0124048874d107a1e1c3a4884d0f521cf411a8077250a082c14e91750c6a00ec21b81f907b2001416a806f049633ba8c8c0491a5a46446ba51d5a3aa37628ecc3590365464e8c98d3e9b5b36946c485ef1b5d33fe26e8cff085635f626e83bb239a45dc6bd8d851b4635f46d98dad1a6946c66bf8dad1a6d36ce0cd81911a4d35ee05980b51abd3456000816101a6362468a920f1ae534762948db30a4933fe26e807700020124376809f014a105c21880b718fe19048bb8161003a0314069823300560eec6d18dd31a6a347403280910e921d34426883d0e661d7c907810f067a35f2015d2e900563622320c0770776353a26ed21b1af6000437f86fd0dda137467f928704de230c38f83eb07de19046e44cff89ba01dc00086ed077633fc1f78d4f003e058267fc3bb1af6145426e8077250a000467f88c304da37648d891771b2634ac0cd91d580020584062917700ee4a140248065084a17bc6b98d2b05aa043c3b0882b0e9e02440598d5c9b67133c2554cffa5121c7a461c6ff1b651c7e03b88c28e3334ac9418d5c89bb105c04f8d7b00ee000402480b70776137463f8cff250e1c648e6917702c200740628d911a6a018c04892710e9a0b3c38f4cff80ee0eec26e8c7f1af614548ea44dd814a01dc94284dd085a46c467f51d5816e105c052800100921bb48e6917702c2007406282331b2235f469a806305aa1c8a8e7c0491a7e46446c351cd80ee353a8c9c5ef1a55464616a810e891f123c69b4dbd9b3616446b9448f85aa2c9a245c48f091643ba6bdd21b1b7a0eec6bd83569b7b0eec03b843118fe105c04f80b704e600040248cff1a9e018c131917702c2024469a80c50e9a20f43af810f1b7a0b546be517984ce35ca891c66b1aad36ce0ae8161002e034c6d980a69b7b01dc00080491a9e45dc0b08d35003a031408782cf24e107de16a81f69b6703040c44cff80ee00043768d4f1b2247640b04c7f8336067c69d91771aa901de05b807693a335e42c6869b0d261bb42d78dbf0b2231fa3b1c7cd0f960d823a2c41f230d190e1ac8b3687af00ec5df42a1a3aa36ba03bccff0542105c047841b083e37646de863d1b46107c20d84191bb201dc6be8dbf1ba6082c68c89d107ad0a863218cff0df61bf41508677077601dc8e58dd88c8733fc3b142a187760004150827f06a6190c1718db28c8733fc6d18643224618f2321c00104fe0d4c1678061009210c46be8dd50416096c0cc922b012248a46c842a1877601dc150928723210a861dd9193077636fc03b8d0f19fe018402483bb239a0974048874d107a1e1c1508d910dda1d12150ccff00ee018402486ed014a10c48c08d7d1b7e099c10580910e921d34426883d0f521e1c32185850ca6196c8b982a1046a00ec11782cf22f23642321cd7d0092479c32151cd99fe368a8e5c65f191146ee6d484911a59373e28a8dcf230d46d692182611ae9274618d89d085af0b5c6ca51b18bde374a8cbd2810371464e0cb8dbea32336fc6878d90a303065c0cc8dc4a2d71bfc37d853122d5348669086549bc7472c0484cff9bc609c4000834f06c633fa65ec58d197a35e23c1c1670f0532f634d8693197945c642787d885570aac0534de3877636fc1dd8de2a2d7150c63c50c9807e02026f1c07716ea0c6c9448d909a7b35cc19f8cf4997b16bc2c88c808f9f1f3c3e8884f107a1f643a683dd01220fdc1308d01067e363216bc09f0d3e1a4c16b8123025e0bda16bc197014a0184376801d018a0344119815502a20c6c5884077816e0eec69e82d7219232f403b8d9d22d501de16b8d3d00ee000429483bb219232f42c6841f250e120c030826f22d60d4c16782ef1bc6364469a8265248932f600086fb0dfa1bb413e86550cb236fc2cf834f197a19ea864c3bb00ee000469e82d7219216348b591710df61bf433b8d7d1b46082c32f8a22a2e3149429486ff0d3e1a4c37d8271069e0d4c2a3836309420bea8b5c3bb05ae36fa8b4c091239a0442864c3bb1a7a0d5c8648da32247096c6be50c985ae34f41ab83bb1b7e18f600080490dda09fc1a783530caa19641aa82cf0cb6) (q (ReplayFast.packedGroup 6 0x324a044c00501460d5c28a86930d3616bc0c5869f05c60bfc0a58067067e07dc044833d03ca34f219ec2d5067a0c6c69540898dda02240fcc31b1b9507de349869b0b5e1ec40308d871a7e37646b892bd05aa033405d8acd075a48820a5c6930d3616bc37f86fd082206141a0814b19ea356c1fb816712dd052e37e86ff082207e40fb814a8683361c69f8d0b23be0b541fb831b15810b8e00280a306ae06a41a0928905c6365a0fcc6fd0dfe104416a8cef1a6a0fdc2c88c1882971bb40a58b0c83ef164468183f715dd052e59283d915d500169448004807747f403740058d361a4c376800500761c7c0cb8dc11af236342c685ef0b5e36fc4e8859102962e0a01dc03b1a96163c63f403b8b1e4602002c1f700761c7c349800500021a740fc8cd11b8216342f789d109be37146d88137095649f20fcc69300761a6c2d781f70e3e1a7c00282ff063607e46bf8d371bc2483416a8acc83f307dc01d871f0d3e1a4c00282ff068207e4349869d1a390cf637682d51a6a34fc8c9834283f30c6c37681f916e62b1c2f7863d1b0d07e618d81f9067a18f40f28d868c7b0b5469a8d3f232616443cd433d8132027c37f86fd0dda2b3c1ec8ac10822087e019805c83f300043768cc91986373467541f780761a7c349800505fe36346b98d2b05aa022634d86931b2216bc6de8b2680771a7c349800505fe00ec6a58d431a4a0b54349869d0b1e353c25781f91aa900ee00280890d3e1a4c17f803b238a1a748f583570b1e105c25781f71b8235e46df8dc51a620dcc24884df15fe27f40f683af067a1f3a0fbc58f06ae0c6c20b91eb16ea06b410f80cd1afe374c6ee863d03ed087e20b84df035a360c6b680cd05aa02ec39140898d3e1a4c17f8d8d1b2635cc69582d51a561a4c34e858f1b2212bc6cb849109be2bfa002c21f000a1c7c38c808885a337146b186ff0df61bb42a1853118e90226349869b0b5e022437f86ed05a237046bc8dbf0b1a32f42c885ef170605248fa89a085a30c6c16886ff0df60d0429285290942151a1a0c31b0dda0d0414d8de48e3f1efc93c4719843e00140448719025636d238cc693000a1a6c8e2821f011216bc01d86ed0e3235e46df858d0b2217bc4e88b83029247dc4d04719863647ac0f284170132361c6b881bd017602443a5884f0ed21e5c110823522da053c06481251a450226000869b0d261bb46648cd119be33ac18d85ef0b5e0d0c66c400584e6014c01d8001000a33146a080c30111001600283568c83030c0534005843e00ec2188005067a18f414d80bb1ad918f605d8d6885370c6c14d433d8176358a18cc0010176331a171c69b0d2636442d78dbd0f5d087e0008ccb1b220edc0968d94811302ec00280a6807700ec13182611af100ee8bc8d8c800b47ac2188417013209cc8e280910e9221343f180050076087c167808924f2352c6a88d411aaa0f5c29883d9088a196c15a42d789be36e2044c41723d602443a5884f0f2e1da4218809904e60ad4157866b046a022418d82579b7e0ee46e3421f882e47ac048874d107a1e1c04c8273043e350c6a781bd03f6162c89182b4843f105c8f580910e9a20f43c3874b109e1e5c3b491eb0862026413982b5055e19ac11a8089063635e46df8dc7037a162c0fd40898442002c0de81551afe137c6c1403b8df610c4000836b0112000401d8001063604ac2918b74811304ac662403b82563342002c74f105620143a5884f0ed2105c6c68d931a8a36446cb8d5d09be14c42898483090a0b5a000c0050076000413d835305c61f14320403b800a0004376803b0c82058400f83ef014a10b41a7835306aa0b3c10f403b800a0004376864102c200748eb864122ee0014044803b230d01de4158758807700ec03b9285246617bc91a4089800a00046a6803b0112023413f834f06a60d54167821f08620eec31e421f80020584062815d02c645dc01d821f250606746b6421f9a4e064c69d403b800a087c05b803b04ae33fc6ce4257800a087c05b803b000209ec1a982ef059e0d3c1aa928704ae05740b0833d1186058c062842f0e3209948c342578002001405b83190077087c00086ed1a9a00ec0b0801f07de029420b842f1b9e35f201dc21f1a9a001403b80490d361a4c6a18d4f1a8e082c12d803b230e16bc2148591113a220c915421f816e001412b800104f60d4c17782e3250e345410f8001000a0d4c02b923a843f0014000834f00ee4a14376871f1a8a096410f8d471a42350469286ff0d261bec34e84311aaa12bc2a192e71a9d34560028257000209ec1a982e3069e1bec68a836f067b00040b080c5003a05740b1800504f60d4c17782cf069e0d5494380550092230c38c8099082e018c8d18091067a349a68ac00504ae000418cc27b06a60b8c03b8d4884af001434f869304ae0c648bb8d7b0e8b4a5c964836305f50c6605980771a81095e00280010d3e1a4c376831904ae0d3c1a98355059e1d148bb815d02c20bec0b1801d018a0d8c11991b50e311d16002800104ae0d3c03b8d4304b6495c6a34319800a00043768d6102c200748eb8319000a1d1418c84171ac200040b080c502ba058c00291771a9a1bb413f86590caa0d3c1a98355059e1c6431e84211a6634da18ccd61000a35f413b831900c601946c9431980ee4a146a680051ac235f413b827f1b5a) (ReplayFast.packedGroup 6 0x160028002867f359c1dc8d6e8543098c061819700aa02443a7882b0f82492416792710026017214fc00119b20ee46744089853e02246e0429f80064a1c14f8ddd0bda364a14fc003067e07e606181f780aa07da0a9d22d044d02be6c883b91b3100962108d0c800b1bec1b58055060e440a001c0251aa200146a58d851a8e1bec1b68d4106b2000c0578d591a8e1bec37e86770bcd02be6a58d4324f202bc1ed8838815f02e40c8804d00ca02443a6883d0fa202bc05c8191009a0d64376829f046a054c8768d4482a700046628051047233c405f821e815f10c4376865b0caa194405085850a5202bc6a74003800a00946a58d431b0a351c6a080b91aa201940c8804d1aaa1e2c0488749109a1ddc1ac8d551a8202e40014025804a00146e080611ac606340fc9251054236846b18d790b1a1bec1b686fd0dda19dc32f8341235202840528152868302e4026825b01221d2c42787970dda36340de85ef04464a2c50e42a19b82371426f8dc50b1a358c6d086ff0df61bf433b85430a62197c63b41f983f20222110c05103ed07e6218800119a201440a9809503ef00dc02e41538dfe1bec0d640af89064782044cd631b8a137c8b54025811200146c2869f0d261bec1b680af004a35fc6d28d69009a0d6405c81531bba06a417f83411a6d009605780a1000a02240fb81a9004a1a7c34982ff0df60db46c286ed04420a846ad8d5d1ae2349c16a81f885430f5c0cb806106b202e492d83db2326012c048874f10561f0415085ef1ae60d0616a8ade8543065c6c38d9b05aa4922110c6ed1b5a4aa492a41f78df600141b68001044218f466641b78dda2cdc59e84df0bde3792057c6fb000a0db40448d85032e01840578d7f1b4a37846b4804d06b202e43ac81531bba07dc0db852505421df4415874f0c7507de6b486ff1a0a061438c41539ad2065c03092df01222efc5a18749029221343bb81b2815f1bec002836d01121bfc0fb8153044202bc0db81ac854314ac0dc41b78dda363a057cd85032e018437f8185004a029429285290a56120c0db8d5b1ae21ef4679804d015e02443a6883d0fa2478c6b341b7832e01841ac80b9054233d40b3886f036d0a860cb8061009a06dc0b38d0b084a02443a68d03107a0dcc2c887d1075d06de37681b68443001404486fb06da1bfc37e86770a8608846b88d6d09be472a110c6fb0dfa19dc1ac85e7068237920a9c6fb06da36140008ccd1aea357c1508daf02a636a41108033017e000487f8ccc844301340cb806119f602b4048874d107a1f4401280a50a52120c8f241538d3e1a4c0a941f78df600141b6808903ee0cf41108789817e00cc87f47839b3635741ac85e78cbe2f72110c00501121bec1b681f70dfe1bf412a81850f06179c00280890df60db40fb86ff030a1e0c0de804d1b0a065c0308221109e1d2c2c74221863601843cb81e5044208e468547839aba1e2467c471982ce257219ec0010dda33ac6658cc70bde0c6c4e241f78dda36b49548b888113022413c80248113001404481f70002337c04a809b0df60db46b4821f0e3107de04480950136001434f86930df60db43c181a905fe07dc19e831b043e00046648ccd198e330c1ac82d5157d07de34f86930112026c04a8783035207da2f3cd5b0bce33d23c1c6fb000a0db428a821f0a45022600280890eb3364c18d8da50df60db46b4835916851c666c98da50dfa34ba0dbc1b712b225443be83db2391190e3a780908c7b1a7c3498da902a7137c0a983d702560bfa291c6ff0dfa09540c28523063618f432184df1ada179c6844643966e291c1ac823919e518f66af8cfb1b52059c26f893e8a47362467c8d5d1b2e059c1ac84df12a114560008ccb199a331c291831b0c8502260448d73063600146ba86ff0df60db46ad8359166e137c28a8d8285c7106490f41538d3e1a4c37d82f706d20f5a044c0050112361437f86fb06da0b8c0a98515886206b62928529099e151a0a9c0bf009a065c030848f063606f42c7874b109e1da43cb8221046a47e428a816302a6053c06681ac8b1f106404880bd0176357a28ac0bf2405123e37d86ff0a8636246ae8d9706b20d0626f853117750b8e37d800506da1bfc34f86930dfa10440c282e3086214942948547094207de17f81f685c71bf412a86ff0df6150c171831b0682137c49f8b4916e22cdc5238069035e33ca171c6fb0dfe150c6c48cf91aba365c1fb83590a622e52044cd85032e01840008cc91996333402680bd083202443a7882b0f820c6c0cb80010dfe1bec66382e306b210c429285292492151c16a84a11985001600280890f5a4a2438f43439b821bfc37e86ed1a0210440c283f702ce25aa19fc0010dfe148c6718cc71a1e332c19f81850f0632fa19ec0950136000410f8cca83ef1bfc37e8411030a0d0c18d81f7091e0b546ad833d19e9123e693833d19dd0d0e6ae8d7319f234ac1fb816705aa249a1a0cd091ada0cf60b383f712710b8e37d86ff0a8600042918ce3198e14c45b841f78dda2b3c56383d91581022600280a306ae02246e0858d03ee17bc9448d8c83ef1a4c6bc80a306ae16346df85910002334434d85af0dfe1bb44e88b83029226846d8814b8262060a044c693000a028c1ab869b0b5e1a7c0448d7f1bc248340a582ff091d052e37f86fb035235a42a18ddd0a62))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc37286ed0d3a061401b8089247204dc098927708f633b4354897912b225144c5896b09d60c9c4f483f921f100ae1678005000609c41b1834f035602541729213029601940008cc919c6332c2118261037a0abc11a82230f2e213c3a58319012100169448004804b1cf44268766800b000c1388363069e0b9490980050356028c01285ef06ae461a012c6ff0df635146ae8d9709be04dc09885411b2a060c588852f130d00160008cc9199609842f7800519d5000e01281bb000606dc028802b012a0172044c6ff0dfa1042015c003036e014437f815d02c2034c0c480bf00b900960448003028a00040fc9287005605ec9348cd11b82358c6d0804b031e04c403280b91a36031c09b8dc303ca06946e28025053d0796001814524d2358c0448da11b82063c0259287005608940ae417b8df602241b6800322ee000437f86930d3a05ec66f8da51ad234dc09880b906b204dc6ed81e5034a37742a084a9090e14bc5d941e59bb645dc69b8d1f018e012c6b4923502ba058c0d9877b107a1d7c0888483090e49f46ee417b811207e4943802b0df60db4001817b026204dc10f804b03360a6c05081a5004a07946888d6b1ada031c24382d083cb1a4c8bb869d09521bec37f85410336079405c83590096019412b815f02c646820f2cda703ca36a212bc04b00aa00740628201059e095c087429b80060224943802b043e066c0258161018a106414d82a105a3095c08842a19ad6120c243927d1ad90a6e001815d02c6022437d836d250e00ac0bd821f0336012c032829b01720d648d0429b80061bfc0ae8189017e0584062801d009601940449287005645dc0a28d17053636b43da82cf03ee095e3b0882b0e9e095a14dc05504fa029c1008da308620b3c8dd80bb2441087e0328089250e00ac0019177238e087c2108d3482f701948bb8001199a485c6618cc70096066c1ac817b1982031c14d81a519c6108c04887490e9a213441e87770ebe06e40878111059e14341eb429b800245dc661804b00ca05740b181b30ef61df441e882b0ebe1d3c08880910906105c211852919c505ee0008ccb199a1bf40bd8cbf04aa08e453441f98112000c8bb81450002052c0fc926919a237046bc8d631b42063c09880650172096c68d80c7026e370c14d815d034a371420e829f890e45a214dcdc31ac635e412d818f029608960b180b900ca0b8c29b87170e9107e600191770296022400081f919be35fc6d292351ad234dc09882d501720d6468f81f7026e1d6c6ed884d0eee14dc0dc41f9800645dc34f869305fe1bec044836d07ae36140a287b5029601941ed81f9026e087c0cd829b012a02a411280908537000c04491770d3e1a4c17f86fb06da07e40db90fe844b45dc0a5815d02c2058c062822484af01942c7422583361d243a6884d107a1ddc3af810f05aa35d46ad91d323b1087e8bb8d271a5a064405c835901221d244268777037206cc69c852f02c634ec0d2815c83f30f5c0a287b507b601946c29177029600046648ccd242e330c16a819b01221d3441e875f246e07de063810e8113022402a800322ee1a7c34981f705f2440a0fbc08900aa0c0c88141e58a5e121c63341bb8002333a044c003011200046689101036f00d437f92108113000c8bb869f0d260bfc04481ad806e44020a5c04b009a34a2044c1450f6a45dc0008cc919be331c661826703220b540028ceb0bde4a24665400580ca013400086ed04e60c6420c80910e9a20f43c3800503f606ec0de82331995001613980010dda1614329866b19d2162c66c400380064a1c0028d510e3e353c210837301124a1c8e28d4b1a8206446a7804f1a8a098c6a380b901221d3441e875f0fa21d24426877706b209f40008cc500aa1a7c34981c50296080410182f90b0a06e409683af0972354a0a5cd4f009e09f40008cc500aa0714100813102560b3c9184089800a000c943871f1a9e02241dc8d56811309bc376859f258500160448dc100064a1c6c691c5000a06b42c685ef1b42000466886fb0dfe1bf437686770cbe2e1c64181491b62052c4d241ad89ba358c0c68da101724a1c0158dbf009e02443a7882b100a1d2c42787d906e6363465d86fb0dfe1b9421584310a86371426f853105a20f745b885130bd617c41fa8317063a122a044c6fb000a0db40019287011236946b48d9306b20b9a0aac11701c502be0e281e08113000c00286fb06da0224943815503ee0c6c0f281b7015e1bfc37d8095013206b20fbc6fb0dfa19dc3c18d88836f123c14d831b1b5235b41ac81b683cb1bfc37e86ed006a00cc8f9803919da104c49f894507b224e20aac003000a1bec1b68089250e10ac04c84310a4600cc057c05500b902269438001199a14543d4833c800b02246e08003250e3634002858d0bde000466880c31ac6015410f8342811302240008cdf0186000c00081f719bd0226001800503f24a1c0008ceb03ca332a002c089000609bc37684310caa19ac12b800304de1bb404484310caa19ac0028dd30772377a002c00304de1bb404484310caa19ac3199287238a0a7c0618005055e02bc1128155017602c493d8cf282ab08d40aa833e844b10c4025804f1a6a06a46e441558636098c20c81970cb60a8404887490e96213442787e30ed21e5c112929d001605540a783d9035e4422057d287015d) (ReplayFast.packedGroup 6 0x582674c04b22d1338e022802299c3156c66fc6c50d4d336604c80970ca9334e0d080d9024533460c791bf02250d260d1827706910ade060808285630adc04b82b0999f141c03e8188999b09c41a94ccb89ae4492664c4fd0a8d331e49d832f166533162a4856e89671124259846499870c441b54cc18e1a1c1a65fc4fd0e0d32f627e8850997713f423c40d381a6056263fc699229531de30f8706970f1c2438343a38c4e19ea1cdc39b002a0e8a5c1c03f080a2dce1ba839c964b1d142ff4b118e161c1a587c4e90a712c363f488150ada1a2c231485b8de61bdc02f806310b52b3e1ca847e959b0474563c6c7095d27f636382f893d3114423e49d18bd61c7c2fb49c58d42160c022837707392696228847a93431b1c08e82f891871c3c383489d8aa60fd2390c7210bfd12a6363811d099612a23fdc7fb0fd71fac232488384ee0d3a437c7110e0d217e084847e8aaf155c2aa802285571304231838108290a9615282aa909f13ac427485da4e60d7a42dc2910481216609a818290af49843664855891e1fec429c8430da121463898706909f112c272484d84ee493a3bcc1b30ef201aa422c3eb07de0dd4882483584be09ac7704783906a39741358e66822b012c24887832236045241ec02d009602b441c81f71077470c39e483982da01aa41bc55907e920d612f825d1d0520be2808188905b3c142c88ef8905700cc0404545834203640ac453f8a8a1c0c29f482980d61de40da482781be056212bc3590322095a412c3030245208e0cd82d5021d207e0f082bf05992066058802f07fa01ba3ebc6210fad205e0d58526844f15841134811883a106c855431b8a0a1c1a131c5070105054e03182630636054a407c79b07390d961b2870690130acc388836a900f014c0d380a6900b19bc38347ff8c46104a3fcd14d06b91fd68e191a48fdf154c2c147e584e60aba3b5c6290e0d053e0a7917d0ed51f8612884130d460b323efc0d102451f76022839c8fb706d40368779a4161de23ecc79b07411f5e2a984128fa71d5c3a047d18ab216aa3e7c61f08251f361fe806c8f970b1c35347c5822246540fd4523a232148a3e1c097012a0d3a129c2530e0d1f0618083528f7f00841cf47bd8e7e46923d8d18b03691ebe08892c502a11eae12c87ab04451eb630885f08f53188c38347a78afe0e823d2c0cd031a1d043a191b70c06043c0d982cf06aa0d223d0c6010eb60d7a3cdc37906ee1a9a3cbc27f06a11b8e38486e285fb112c1c2846285eb0bd434c82fc8f2b06648cc403b80be00ea21bc04d086d1e2e0268de28f0f040487e409184c602423c2c50b0fa50536133814c8f07108c8ee47818b62449a0fbc18f03ed1df60c78b0e862b017c18a477584c21e123b9c3cf2239016602480588bef1b9c2fb45f58dce17d22f9c6e70be5138637484e08ae31aac2b845738d5615ca0a7c061029d07ce02681f280df017c037422380c6088a0a8c06102a101ae02f806a87bf01941ef43af809e0eba0fdc04d03f507d602681f4822b012c08a411180960442089c04b0225043e025810e87bb01941ee406d80be01b2233c6ad08cd11ae356846a88d31ab423444658d5a1192367c6a90d9d139637484e489c71ba427143258dd60c92191c6eb06450c8637583208da71aa436944638d5a118a3b8c32d218115d635585748adb1aac2b6456f8d5615ba3b6c845102d17c642a85f0838721540e1476990aa1f723b3c8550f411d8642a87708a2b20f428a4757907a1d5a39fc84d0e7d1d7e42687d68eb71f343e547598f9a1e9a3aac7cd0f291d3e3e687748e9b2044407474b90221ffa3a4c8110fe91d1640887ee8e4f20443f0472190221dca38fc835104d1c7641a88228e3320d43ef4717906a20622c6c85f0b191be642f88248dcb217c40f46918f8620ba31ec7c3101118ee3e187e48c3b201c416460590562012301c82b0ef9180642e86f88bff216c37c45f190a61be22f6c8510df117ae42c86f88bcf215c37c458f90761a422c6c8370d211506414861c83871e040e1400d8e4e0032291c7210019145638e800c84af02cc024825689bb01240c680b5041600a40b2825689930154938448f8dd24a6a245c5050991109602290fe8403015410044178dda1802102c0550409080e02a8202840f015410344138dda180a091c05302450fe6376860487eb1bb42ff400587aa00121edc6bd226d082602a820887af000467543578002338a1a1c00119c10d060008cde867f000466c433d8002334a18ec00119990c660008cca862f000466342e78002330a172c00119810b8e0008cbe85af000466242d180023342150c00119d10a7e3bd81b2853718b43834257a44a0162113c55f0045089601480b50eaa483a10fc8350f4907e605a920e83cb1c4c86f41b78d7e1b6a048c063032e0c6c048814e82f7065c02682d5253d052e2bf839e8123089c93f876c80571c0c1b4400580061a7c349800522ee1d12002d289005649e40018271000a1fe43768c8700060d4c0d582d68057000c00287f91a920014001802b0ff209c41a980a306961bb46c585ef230e19541548b75043a2a72015c00304e20d4c0d587f905ad001601586930d3e001417d869f01130494166405d8f861f6a015c1bb000b4a241678005000609c41b1802b24f6000c1388363069e49e40d582810666)) (q (ReplayFast.packedGroup 6 0x31c7f3877d0eba4464905873903f2413418a81e08f97014c02884cb0275127e4538acf078e0f441e790a12146429424f849d0aee1f2a18ac235049e0c5477a4acf87a20f3c453857f1ba642c424f849d0af21f2a478c4510a062b3a0eac84d078e0f441e781f508ce0752474c2d504ce33420eac01b001e04d485890a10afe0e841cf81d5072a1b0c2ef484d83ea01446df8e948d2318c403e841483eb10fc0fa88f08c7f16142f041f5813e026c0fa85251ba515ee00d800f0c52189c1cf41f587620eec1db8435088210fc2bd87030cd219bc04f809d013601540298051008e006c00c85251d3e39c47288e8b1c463a9473282690b2221347178061032a1d4c348863f0bca0fbc74d81f504663962426c05100aa027c04d85251ca23a942c8826900a6388c023801702b604d40c48e111c821e34063818f1d3601940fa87231cb20b3c4268dbc8af70ec41dd80510af636fc74547378a0a1cda2bdc57b11cb006c00787a68af70edc453857b1b7e3732453c09f0136014429283568af715ec4724895910237fc6f381671bf922064408deb02d6389a440c16d02ca37a22bdc01b001e18a42bd839e8fa701b43e980ec88cf371c23388950db2220426a88a691cb11c438348a7813a024c02a80510036003c4538e6d200e375c1d085db1b960ad46d448a780a2006c00783bb07621e9c73548818db2014400d800f09aa134446088810bb2176c47248819102229c04e809300a2236c15a82971cb60eec81f48e591b20e841d688e39bae39b2463c0511c260ee470548c58a4e390245dc05300a238941dc8e1e916b014472183b91c7922566e98dc7013e026c268852688cf0c3c6e384d50e1a119c36e8dc11ba512ce313858288cf12cc2ed85d71bbe03946e384d1112a119c45a843f1175119e6e384b111d210fc2334895878e376a259cdc71bc2006c00783a1013e026c02884d10966176445d88e50712148474583bb2145224e30c85748967371c2688ddf01ca37846f184b11126238c46284b3116d224e6ef8dc709a203943868de11bc6006c00783a10b62006444988bb1c120782449c70d1b8e12c447484f1071211ac3f687e70e2e1fc470488950a9215b430c889308921ada44ac8c7112a18646f24e0985520dba6f2cdc709620e2404f809b00a215b469483bb0a423a2a6f1cdc7096222d446b88db09a20e242ec84679182236422486b7226a119a6f0c01b001e371c6ef83a101ca16c42588051087e22d446b84d107121844460844908ce1fb43f387170fe215b469483bb1cd523a646d88e9119212ce27884490d6e44d42594ddf80a2014c09c4ddd813e026c2934ddb80a20ec47364dd99bb20eec1e38f429bb3014470583b11c11375e1dd83c720d9375600d800f0af60e82184c6c1061235fa6e9c0511b9f373c85a83d11d29373e1dd83b91d4537360288e9f077642ba6e5c5db087e22126e4c44908c5371e0298051062205026e2c05500a20edc1e78e4c83ab014c0ea4dc1813e026c35f85269b7f027c04d85249b7b014c0288e2305aa39fa6dccdb9204e40842c390289b7336e485a8589216d36e62c58591217936d62828507073936ce12382ae9b5f07741574dad8aa216aa6d4c0511cda082c81f4da78bf617f42d2443784b610da33cc195032e453a012c0b1033205ac26f87cd004a19e26d2c27b1bad1e7e04c80970cb11e36202877586ea0f9a33cc0c902d6054233ac1cf0401187622b829986fa1a9a149c6750e0219e2146c195019a05943d741f580ca17bc0de828d086e07d43ba878d05261a4431f428d851a088c3cf92010d224ac414c863e851b0a3c146861d0c7d368e42e86d28bf310bc2fc837d07d11c7e38f87fc9b43210440a856c8edf1dbc0bb4d9d8d621b326cdc6c70d4d363630b8d8c9b33114c1cf4d958a9615b26c8c5010a85363e18191549b1b0e1c2e3856c96e7160c0228b729b171864196828b0489362601f80869b0f20743aa82129b0b07b48074d838d7a35fe38686dc9afb1c3426a86de9af71aa426284f510a535e681a8ef1047241126bac4ff0e261ea26b9c6bd0db935c635282cc9adf133469d4d6d8a4607da6b5c4d30a8d163e2c78d698e8a118a6b1c6270e0d358628384109abf19143394d5d9e323c440b38ea69ab71ad48744d578d8612aa6aac4fd098e269230ec61d24d5214e42985e69a9b1aa46a64d538a9615ba6a6d2611a97173c3674d49889611926a3c21d07b240dc7b182d51ff916662cc86a68bd717ac38b856c9a6f07b47ff4d319a623e9269acd351a6d350635a8d409a6b34d478d816b1d8d34de69b8f929a830b7436881d183a2212a69fc1ad06dd34f63a2884921a134ee35f86de8fd71fac2f34b25964a118a69cc8150be21a1c2b74d379e2605b475b4d3582ca059c7544d3382d63b3a698cee902ce3f4a697c275039a080a696c26f1a4934a6341868b092d349e08e81d588a212aa0e9c1d303aa1a9a692c1c50405348e03284230e7d34861f983fd1de5347e0608249010534760d181589a370f1c8374d1784da091c68ac1c704553446778802d1e7d343e2a590e89a1b1704685c5751a13439c3674d038a9615ca680c6b50d9922be1c28389115d33fe3548cfba1a20cb49304cf58cca1cb442343f987f2188c1f34cf384e20aba678c27106a133be3ad880099db09dc0534ceb81be) (ReplayFast.packedGroup 6 0x31c08891b70ef6026c00b80bb036a058c15a41e780a2014c70f829b004a38f40c780c7022246dc3bd80bb05b206d40b1816d03ce37ca16cc5310031079e02882d903ce395a16cc0bb00a2014c70f818f018e04448db877b00aa393404d801700c609846748435036a0ad60ac81651c5901b60b6806c83cf024c007824b00fd01b6056806c804b01440298e1f0906009474984871d2a027c04d852882df006c00784fd1b79009625880511b820a6c04f809b0126006c00b800f09a6135c0b782d90a7613fc2808e9502b60e741f380811c5a3a147488df3006200920b7c29b00a2370426981e71c7a02ec0298e1f031e135c258852b018e015472680470a7a3a54249841d02de06d43bd91b703ee208c167862e82df3704389805100a6387c0c7852b00aa393466b8cd505360274049800f02c605c40b6816f1be602041f88433056a3982317c62f1cf110ce05d825b0866198442988f48867011c435851685b30a6c0288dc11c7a079c19f8093001e150c383850b110a33442d88e8505b2058c0b68df3010218c403f42d9853600c402880bb00a6387c0c78dc10a56031c02a8e4d19ae335402381b50ef61d5c8db80ed03ee11241c182d305b2125c3f987490e3621240e086d310da14520f3c0511c7a0cfc38781e709fe1daa0f5c16d0fb5079e02880bb00a6387c0c780c700aa3934023801b001e0e747428d29006222bc2ea81eb10c622c4455887d03ce0e0c0f68d6c83d7011c219838510ca22e443f81eb03da1c8a442c0511d2e221c2e985cd1109221e0288e9711de17444434dc180a238f46e0853111bd37060288483013e026c2938e949b7f01446d4ce3b076238f2694c0511a523a141e28e969a530ee4463c3b11d1918f61d88df087970ec472f429b8c7a0a6c02883cb1cda20161d88e6a8f4f014c02883b11c390f2e14d83cb026a37623a9c3b11c9518f61e383bb05360f2c83681351e850a6e1e58d29053618f41dd801b001e0e7423a88c68c7b006c007814b053718f41e5813505351ca602a8051017638ca18ac31508870d9440288a685370a6c69484270c7a014c02883bb077237ec70984911b5201443a987a700a637ec0ce83f1008e110c28b80bb1bfd145e39484448887110c28b475380be01946f384051c19145e02887a700a637ec0ce80470a2e1d4a6d4c5311bfd34a631e83cb053634a46d485311e3d36a60288e0b07a23d3c6df86d900a63c3c0ce841d016e011c00d800f1b521d4c31d857f073e0fc4222865b0bc536fe02a8f2304b6099c1348f2f1e823d441b1866b114d36a604f805f00ca3aac3c68f489a5318f409a83ca9a4f087418f48cd8e5e1b4a31ec3cb00a218f423a8e0507763ce231ec29b1a4e01441e58053077638642488e370a62237c26788cc8a2f18f428b4d2780a234a473647d38d4a1ce634c84ae88ef1acc36843cb87960b2c23b462f813a026c389835088ef11dc1dd83cf1e9511de02887391c150f2e6d483bb079e41ca1e4c3c921420f4c85243c987920f2c85842e5876a0f041df90a8853736fc1dd82e50c5e0a6c6df87d3079e0f1c23b90a091171b1c69347d38e261c3c3e983bb114e0f3c82947d387761f4c105888a9b7f0a6c17282cb1b5111de2a3801b001e11dc6dec4ff073936a60288e6d076e39ba46bc62b0e0d0a6e46b82e500a20a6c09a8e70914f027404982b485370b9431788d7114e014429d853d076204d426981bb053639aa45bc09f00aa014400d8dd1000b00141a048af915e22ac1c388b6914f235c45382e49a9313ac6a448d7800218bc17288d70a7614f409a84d30536375a694c3bb07a2239483b4cd18036003c1d0862d07392b3e1dd8fe691af0eec09a90748537006c00783a105360e72317c62f11bd229e02881351cd91f4e02a8dc5203d1f2e1e783d121610b96028801b001e0b947058dd907a23d3c0a5862f05ca014470583d11e9e3ce41e78f4b0db2229c46e83c71bb22b3c3e5839511821f4c46b4acf80a2382c1e88f4f11ca3762453c2e500a2382c1e88f4f079e3d2c3a88dd88fa71acc3668841107e20543f88d290ae10b961dd82e48ea3134c47242e5918e18bc02882e50fa621a424180551c02014c6fd8e05013a026c02387a7083637fc05d88e919a21d4470347d380a60144267813a8f4f014402a8e01013a024c134826704b6385470392b91c0506fe0e081bf0b191ce61db8e0e85cb0144708805305ca04ec39c853b0a7a134c6ec88c71baa1c1a3bec72f0d991ce60288ddd1c2118be29580188b5b14942534091837a02422d4c54b0c1615ba233c6a10d2a12aa18ac09d012619b42f1862f056507d62d686950b51075628189a4804f009c8e0401980a2006c00781f5003239b41e783d11bae41cc83b81d51e7211d43d341d5803201de029805101ca04e200cc1f500a600643be8f86803300640fa8315013e026c03b85271e9901de00c8467088210e40fa884d03aa136422e809b002e00a4063877d1fde063c3e98efd00ee058c0b2815b1f6901de02a902100520274076875700ee1dec39c81b303f20d5493d90548fa705b43e9477d8032377224fc49f1f2e05ac765449f82da059475d41d5879e027c04d81d4862b006404f809b109a0f3c09a81d58a4e373200cc483109a0f1c0fa843908820154029801b001e00640ea87cb093e0e846ec8f832036))) (q (q (ReplayFast.packedGroup 6 0x63c06380170032044467491b704ba1dec72481b502c6059468e8e28803303c40288055013e026c24184911ca20ad4293400d844a03b41a4801909a611041a4801b001e089400c84d3073a0fc414d802500ee03b40ca8cd102de135c267852b0772106c1d484b1018e01442bd83ad074a124424a848d001a01740458065053a3a6a045c0bb031e106c0638051008e49ac1b184930e46145c8c19171037206d416986610cbe0d6c14b816502e210dc8ff81c10116336c66e90ee81170f741ef84e30e3e17d202ec29b004a01dc07681950176063c1dc841b0752031c023805d00ca0d8c249872322e206e40da82d507ba0cbc0b2817106ba33bc271405d80a2398c2218e9c801b009414d80c7044a12c40768349032a106c1dc8019099e135c00d800f09a60e742bd848d092a0e9405d818f19a20e840b7852b0702011c045826704b609a4130805d0eca1dfc0fb81b503d207bc00680e910fd017601283a501760fc4208852b0772106c03b83a90536017431d84450c7e22f412080510c2a182444b88ed07be1f5c1248e628483039433288310ece1fa489686f702e2090443c8ccf112d18fe3668841108e212c3f4872d0eb6199437a86f306ba118c42888a48af702ec0c7852b008e219c465857b02210066012829b044a03b41a483b9083612c406380470032120c26584d10882063c05d82d9022221a446e857ba36e23a4674877b04b606e40da832f0e561b4a220c8e511690066012829b00ee08940768349032a106c1d480c700a2100c71f8deb116a0194078863d003210fc220819d09222324674857b04b6110c71a463d81da0094028809f0136230424888c48a2b006c00783f1087210ec1cf88c111b617541d688d888070b6446f41f9805a017c063818f015a07e403642b589a60ad20cac09f00360f9c1a4801b013e37440768077004a0fc42008403080a06541b2863d0a2a18fa0fcc741241646dc1b18111011e0e940fc4515853600b407680770162110c45a818f0a2918fe076802500aa01440238deb1bda106c1dc80bb05b2063c6fb88a70cb619ac28b82691bf118f6028805f0772110c6fb41958692101411280ed004a01440ca805f1bd60ee416c8df70ea221a20cac349080a100407680250536039404d8051002e18f471a8deb116a02f405a81951c4e06240ad40b5805a014402a8e3304b6031c02380b506c518f61a4840507e203b414d80c7004a026c02a8051008e005c0c7853d1bda37bc05d82d904b6124c0da816302b6220229ec18f053600b4056851585b207aa1e5c18f017233a21d4c09d013646e400143638eba0ea49584349804a03b428a805106c60f2c12d80771b7e02e40c7829b018e011c1a482d90372124c1868860869301440768363004a0f2c6df835906aa145412d80b9031e0a6c04d801707620b6473b8349036a058c0b281591c550d260c780c700a2011c3bd8493236e018c03081f71caa38ac167834889271dec3bb91b70e7e0ea61d4811086c703b4012829b00a236fc0c783630926229c11a8355049e18f4016842982da02b43bc4363804a0144076829b00ee0894694866b0a7a10a428a86d91b7e063c45b80c7001e18fc05d82d9062a0d8c031805f10d239546f884ff1a3d0d8e134809d013601440238723059e0b5473b836306a118fe1d880248a7b0ec4747451580aa01443a94493813a024c159443388e22392204c7e908c50ad6668829d8a7a1c1a125c16d02ca3afa112c29b01ca014c028813a83f300b402f80c7031e01b405687410e7a46dc28a873f03de043a0f9d1b7022103c600d800f080e10ca076c3bb0049032e0ce8491022102d68c488e508ba03c2035c291065a0d8202cc3c707a24292012c0250536032c7eb80b51f9a01641278051067e0274049800f00fe020c28383d11fe2110c33682b280b300a476580ab03e601643a0806b046a0274049849280b307cc76580ab00a63d6406380551f7e00a4911875700b203b4107845d1fe223941e38fe683e7026c00b816303f102d614d80cb004a026c00b81f302c602d40fcc159093d02d614d802501963f5c0f9816301ca01547df81f90e661cec39291af04b6082c05a8093001e01fc11a829d044a0f447f842258cb601547df805100a6092c7e3813b23fe1b6431f41f380a63d640638055044a3efa065c29b004a00a402a805308120ad43a4808d031e06447b98f5d1ed20f1c1e783d105b207e41058f831f0a3e2439987350db246bc8c488e508ba03b400580cb03e6350426988dc8e93009414d80b30052015402983c707a20b640da877b24461d5c3b581f91eba406c3a490228ed7014c82690571ed21d2647280c708ba03b215ac07705b200941e883cf078e0ad4204829b016600a43a480c7031e1ec216cc52b05b11d26028833f00a6006c0078f831f0a3e2436c8db506290ad6204829b01ca014c028813b096200941e383d1056a134c26784d710e221cc43c84490d661b3442087e908c613ac43a462f8db20c52249c30d055d102600b816301360a6c01283c707a2056c204443388e20e72204c16502c602cc028833f012601540298047001e127c7cd8fa71eae3eb47db8081031e101c20284091f66110c03284191f4607e412d916e856b0b6443b407780ee0a6a0f3c26904c240e2012c0510536009471e81e70a5601440298e1f031e) (ReplayFast.packedGroup 6 0x2a6e02591d095332a64641860f15352a663048615153129e655a860d0c1e29e255acab50c36307251dc60f0c1228ea6d0c6090c1e2a926c2cb0909da2b9a6bec6e9190d23be37488ee9adf17c43e383609adb32d430a8ab69aa313c42748c349837354460d861b156535a627a84f312d535661ba83ec9aa3184c30a8a749947328c30a86111551328e65186191565353e27984e917f9351627a84e9131505d627a81749a871b142ae86a69a67140c03d8397082934a669484e909e6300a694cc0d09da31e22b7c5c7098a34642b74d1f92a213a44a948578d52215a68ec80d0da1346e1c08c109a33439c3664d098c4e15442ea85829a072e840348a6899df1b0c3534ce98c16183c48c48dd8c16237266dccdb09e613d44b34cdd99ba2e5427d895299bb13cc27a894a99b7301427d899099af335c60684fb132d335e27984f512dd335614590f89163189c4584cd1987613b45f74cc78c1a182c5f24a7f94fe13a454044418c1e110262dcc5b09d213bc4b94c5b986613d44b84c118c1634246ca4bf98c3217c2592cd95141b35a440d49d1889626762248c5a92c713e44b145678ace43ba4ccc4eb09e231d24bdc4bf0712118a4b1c4eb09e2261a482c4eb09ee300a47ac6b110a523be22588b891db0e3458648e989d613dc2788bf891cb13ac2788c7891bf130458a48dd8c1e297a46dc2810c660a4a46cc2af0525164e1d685bb097a164a465c4f1125d164e2c986d091931b9441f4593908e1c742c948c58a921ac492548c1a55e19ea45ed2bf0cf522ee36282fa836f13440db48b98d5a2c9245bc5d90db922d601e808685330dec14c48b18e12176c33848af896e130462f48a78c16229a456c2810cf522ae45586190c2e29d2455caa90c36303a453c60f0c1a29c2452c0690bfe1c9c1ff489d913a22944af84f312e5229627a84fb17c5227627b84f109f22592040c03d0101225e4bd84fb17d9222e5c784fb12991e860d787a0910f18343058b96910b18343058966910306bc3ae487f885e19da3f9c5d90fe521f684683b1210d21e65df90c7177121de225867c90eb1b9c2a5860b225d21ce13f867690e3017c0308ec31d76208c030805f11d634bc2c88eb090db174c2dd8a0c90d71acc637486981460d4242fc503072e217a433c4c5097a318239ac6b30e69219600e801f046602941f7484d8142028c42642ab89820aac369486388ae008a3aed2a70da1194e1c086528e3f1ad4367437d86fa0fba155c50710821fa4155467f8d86129233ec6e70a9a1ac438d882a8bef1d1440d4441888219f433f85f70e3e1392220c5ed0eba44ec2204861a1e2213a428c02d00752136119802107dd20e625b88529057210436748298be2210436948238bae15443f9c6bd0b4907e622c86a683df07bc0fc47df8896213c89e84628fb7322c6588c73075a143485747cd961a21023e5c99d120a266439989308f63346c73747a78e1e150a3cbc4c108d50e961d281408f0b182c6874781871244b23bfc7c722911de602284148ee706bc3b5c85d21a11d7637389d08ea70e2431f475190821b323a4cf190a623cf20bac1af02e91cee25c8c2a8e6b12ec4294197815a20a20a9c19702a500962d98024802f02b400b47338b7a36121e4c4cb111504560ce811485371acc14d416f865605ba172c2e507911cae05887cc8e5300b441c47258e1e19ea36cc6290cf51a4608687848cc30694076406d805a01b2329c5070d2119463888e088c7f182c6814313862635f231ec1a71b4918be0d5879683ef012c0fb443780c201946a88d4f00c635149438d431a32356434d8693086d17d60af801f0dda057405183ef0346000a2bdc621113914f60d280e08a2b1c2c6b7449b81fa363a249c27521d5110e27484f31159110634584e4886f16442d788ea8867210c3674409838a0802201c5b70c3233121fcc26f040d08160e2820487bb1a8c2d543a987f2105a12bc02904ad0e963ef814286c710c41a4c1ab0a490c56663832706562532134c4eb04d10b6683d90830bde40d215ac2b505b2184c3088c0e85b30ad4651861718350ad6304860d0c16304214eca850c2a313a14dc4b70892126a134c4f909ee258a125c24b1a663e62131c4fd08f509262e181ea84830eec02c42258d8a15442d241ef83de1e020fcc1ef0ee63a820f7c3bb0f9507ae2e885cd1425070605f882a832b071c0f041718162107c01d416f89de455a078c55d00450386070816081db10b429240b58e120c4436e409f8c46157c1f283f48137140438788d681171944052865280bb00fc03f40538c2e15b2012c6b10a923684367400f8126003c131807e801b0094006805d0776014c02883b71c4101760298051001a009402e83bb1c2d01de283818880bb100c012800d00ba03b43a888ba80bb0eec3d340478a0611fa00dc4eb0896118a00cc84109d6112c2044017805a07aa006c225053600940768349032a003400b843305360094112807701da06541a4800d002e02c4033805f07520144317801b09a6132c28a853d1c6a00640ce80b48037006c007839d19a2104200cc22501da134c265884d0c79005e1dc805500a2011c45a8e531d3a0fdc0fc400d804a0a6c03b822501da0d240ca83b908360ea402a8051001a1ca47198e4f1bda394c16c806501e21b6400b83151c89005e02880551c66)) (q (ReplayFast.packedGroup 6 0x12c43c68505072a0e4c23a846d23f6024c04b8095013203043e182930cf6191437d822f07d2060c75880231e3203643538cdf0d5e168c6948b2f171a32dc6128d47191534a635486d1108235f411a8c1d1a5217c47a5c329065a2d0a5c1d0f71e322e0a788cf111e8315e43c485d503dd3c463c6839503ba2a9c21c8a7a9d6300740b04e198d8a0b0c353478d8af215442ea84d90d861e3412780c1055e193413785a68f1b15e426c86c30aa217540ec849b0526193410085aa8af3189c3c682350afe15e43878d378cf623049524b8381f20b322bcc78d046a15fc5c185790f1207ba5c1c395072647ec04c80c105261e7c1f38f408af312c401f878d046a15fc0ec857907022e0c26c8e1909361f5c1a5820500063c4406082af010602741c88f190046116435386af11ca00647588cb1144a376c59785bf1a6d3c4601f878d046a15fc1028b830af2076470c87d705261e7c041839117060d2c001803f07021e240068f190046116435386af11ca00647588cb1144a2e3459785bf066a3c42758c32d1afa1aa436888531eae3d2c3078eb11ebb0cd45c44f598c3609127abcd7d0da6214c420860f0fd2314400d8c869e9f1aa411a8c1d17122b445be86e7186633ea7a6c9c913aa0cd44f24e198c4e08c4791857a847b0a2c11e48e59c3223927a5c84110961fa43ad835d05163d264fd801b140d376e65b821d17191e3601f81dd0f1a030404182af080a0e5413687d71bb539b61dc83d11cd93ce636381f88f1b15fc1498f39085e1e327a0c6270aa63cf620981c71e453ce62bf862703ba0a4c01f81d90af23c8c3cf8083072a376e24d88771bb62af243bca53157a2adc5448a9d156228f415c86a910ed3c8e209864904553c6e07c80229e330afc1608022858b294c5538abd14d23074375832718661aa46de885285870b0c16247399e3204e408d816081e703cc08c84590e72038a78cc119027119f6354867c9e272a9c54e850d15290b1616280229e23412c740820b202d3c3e13e82028f6f1edc0014f058c1a2e5277ccc0d07b231e2619c4f118651dae19a83270ed53bce73990450416403a461c50111853b867708dc78986371a3edc7db193937de1c28c569b832e841c28bb097931b1c8ad4b1d9bee31e2566cacd09b12bee58e8afa975f37045d784bf179137062618dc09dc3315c25f8c9c80332f7c5ea8bb1177e00648ac4ecfa0ce358682083591fb12b1e03e8d60824304845634b6788c6006c2248b669d8f0c9c1924b118a022c4206ac0d501ae1a9a107c505031108361069001041e396a761c9f9096a280a75fc16103013ac64e485bf164d334618582f682a741a483a900d1f5640cc821804f083602f40de815284231acc3588c6a841b08341088e46920b24146684ea98e1e3a0a1f0d10f108a0f8488a4ea59a361202751c4c3097a30aa74fc4bd17453a761c48e1089c7112c27584e29d371b0c2d34e8f99a604ea70ece1d07763e0a6c6c54b1b193a3635a8b2c9d17334c0c14e838a02151a1a8c097012a0d4273fcdbd0d9939c627584f717f9399e3738c5089c7138c2f64b25990e13ac62845c38712170c5924c01813214a25f6cc0109d613b45f64c01987213dc6004e65870e172c4494c2f889611346174e638a0a11ea72cc32d155939563078aac9ca312ec61447358d521cd2727c71122660dba725c4ed1811392636186a701e3156c0784d439a86008a722c38f08fd3906022839f1c7f00840f04e3b8976130453e4e378c1638a26adc60b0a9617246ad48558976215271ac629082938ce22b8ce09c5f152c6ad4e279c4e1b4a715c6190c162a12714c6cd1c4f21046a9c8151aa5388e3f8883e91cb23946224e21820e01ec03b4deb9bd6326a70cc4f109d230ea709c5071c25385e1c48bee916f1c243608305116d328e02080ae8ccb0a5c2e286649557328c304860f0c162aaa70ac4f114fd384e3148b869c231b9c88b8d9495670a5c5594e0f83da1652706c42f05320fba455c79b073d229e45388aa90eb1aac43a45f78bee15d2705c27d0ce9215635988549c130a2c85f4e0588ae43da701c30d24c5380621683ea9bff0a3c3324dfd878e08626fdc4570d4d37e621f8cb89bef10e460144e3a276138a6f7cdd9177d37b614886649bd718d46494de5838a16aa6f1c70106dd1df6359877d225937861c2912c97c705140c1422d838e08b241cc6b3107123a64748be29bbf0e1400d4ddd9bba186c3068a849bbb2fa43078a6a9bb716ec5584dd9889643726eac01300420e725c9c38517252f8e5f18c3389e613a45f04be397c613b46194dd38d0a22e266fc55119bd35f63738d7c9b9b3734306860f14dd3736604861b1545372e1c28c0c853b0a74304860f150d371e2628c449b8b0a3c11f4b1d897e2c726e0c4c5174936fe145835c98cb130c57a4c27984e12fc2628dbe8f2f13c43cb47df89d61f7a621cff70a6242e2613cc2709863192613cc27097a310a632c4b518c936fe25c8c2e9b7b1ad43588b269b6b1aa4429452181321482296c52d0a6e3f926d2cfe30a62425a6b6c189017e04ea642c6b50d662b5a641c6e90dce32125dec6e90dce2ef2572c4f309d22b92116c26d04592c0635986b516010fa61ca837507d1307660e860d0c1e29ea60ecab70c36307a60dcd6d0c1e182455d4ab598361834307860914ed) (q (ReplayFast.packedGroup 6 0x126275fc2b905b5347627884c11a393ac615c833505b53a7e3158711055219ca706c3eb0c522112661c1d3046505d6197817498b71c3466144cd8d7e1332408c50b1021273630f89cc92c7258c62d4d138bf6344a6cac60b1b291ca6056872899931b0486c472380961c8a33cc18d0cf11f863898cc88f2b091c3f0440f80c21e52206c40f0e0a103203ac18f00e92fe63558bf89a731aac69c4e0589da179a266c4cd0db537f614b90f89bc313dc6f04dfb89a6098a42ec85d0d9d14e60d784f50a7122f645e86708767105c24985ae85cb0b9474483b31d4137de1618f389bb70cd41ae4dcb817e020a6e0c5550726160a6dfcc73096a315a477c4eb11dd11a622584689b3706ac1a74afb8c3a2bea007c1dd001d1cd630684f30e690fb61f6800285270a4c5ef4d5f8d8e37ea5c1c1df1705351e0e28bc899c30af4670422f8c9208bc33b4d37843a08fa694c4c31d3d0d3687f813a863b0c741a682e299f70eb46394cf38dd21bac5ba4c658726114c23f49cf939e2dc42768b4a9873186c3078b50939f13a42798b48939b191420b41f98c36183c5cd40198d8607e2007c019001e267607e818891b3273427b89ce90ef174c2dd8a1a85fb02944ce422f84da09cc20b40d98aa6189c3228d17082d006628085051dc2141c28080d900320fa206cc62701b21c0c2d8867a8033036438186270032054e2ea867a8033236436988410fd21aa40a98d7d0a0e14142738019183a0bf4193882882a7036446c85010a0e141438186270aa623d42bc8b730b623b841ea85070a0a139c0a9801910ee08ba0a9c5050a02141c00c81530da530ce022858291eb189c2ea8d5e81b32364007885301b2498c07e82c11d7d036646c88530a0a141c47a850109ce1c0c0078627059606040b0912b1a1227f433885b10936214c0b081ad01b1214e050919a81b3036409d84b110a530be1968c01864e294a58ec7c319e527f63cf87e4845f2af46128c57045e322a4cec099055d0d368c2834d04720c62395c02f0e552366388800f11b123d668b86270aa615e420b866b16e5236670180fd061a0b040c0917b06d521e61ba802290a70fa4354885280eb031c088400f80ea077401e87110c4e003c38387c18d3e380a007c7110a0e003c0418097012a02640608e4f0f820db243bcdf718492046211881090a730746be8dbd0d9a21043f482fd10ee0ca442948258bde088a17ecb6516ea0bf45ab47df804200740b0917b01461f6e6e8800281270dec1f34075812601d43c6c505021611fc229874988aa198600690f68c3b13146324441858a3ce4702437d865a36fa03ac0930f12189c03a88c304af0cf41d8833e83430254600417f823a2f244fe80f984f6080a04ec27f0cb10246105825680eb077404e81a100ea141c01e80910126189c0068f1901f2160c34a869b08160df470680a511b103e6048800d21ee068404e81dd0126342431385b10aee00f40068f191afa2394770861d00ea141c20583d507de445405280a3085e0abc1a780f90cee1bec1d490db0d4e1abc0bf43a99bb62af20bfcee102fe05144728441058a198443b4293971a0cd459741a1807a02740ee80931a12019c04180c10f3e0a4c2d881a0847b12c42538c2683433b840d0801881e71aa4414409d8122077404986270dda154c2c1803d0b6215e41ea87490a0e0f8c0ec90f50cd20ea410d822b013a028487b8525047a2ebc4728bbf17622f7c5e5844b0da621043dc84e510f20514079423d8b6203e607c8ee111ca2f8c033823d0f2221043698abd1916289462b87df051637f211ec7b9047a2d944278b74847b1ee43dd8767064e0c9434784e5153a08f45034749810602641f345798aa6189c79e857a858b0af46cd41a189360b140d083e9993a10e461241a1865a36f47a786eb183a1b4c42b884118661d9c5538c97043a090a048cee10c4e1e240ee801f012615542c18d0901220fa428380750af2102c1bd81a08af319bc1578707014206ec1a1816110b106866be88e50c3a15e40d0461d94d22f645d88bdf16862f54194860f0d5a23d22bcc49b069506861ea85070b621e2430e81a109b20d0c2bc844189b223940bf8ecf028a0b1c35386af08823c4c330c32d0cc111067fa909706b2416a0d0c8e50a0e16c40bf8d7d028a05840d08121095e21dc357832d0cc2322c65b8ddb088119866be86a90d9e214c420860f0f72321c4278c508c3b19840bf43e9802a007c041809501821e7c0b086770e0605fe07e81828123189c04980910a0e0f9420540918dda00840ee80150c4e024c2aa8583003e34243c481630106025c04a809901821f0c115820302c2149420b87d70cd21c1c0bf809109b20fa441284d9027502461ea86ed0bca024430e86af0d8e1d2400ccdc100311d260a986d1144a32c45c68c25165e07b46fb83352025054e420884b0fd21d6c3c681530a6210e453d928d13dd054e42087e90f1a1ee44748b1d09c2112c21c8bee812323a416382bd02a602445538bcb18f232746068b1f0dd21aa430d8cfa81231d242988fc51f223f4c7de80c901211e3663c8c451b96006a1d9c3b31d25168e617899d187115e628f87da89bb21fc1f543e99e763ea4737904120163f6476784dc845f0cb430d88ee8127189c2bc85d501261c3c0ee8d3681273d0478882350af215442ea8627007e) (ReplayFast.packedGroup 6 0x171c68c4231804208ac1188279013d43662608856a07b0f1c81e4011803a00440f050c18dd60cac6da50bd8c521c3c86f4da78c3e3e9c6d389cc98ef1bb463b4d4b8b9e352c14b9294a16f1c4431582a90cf542d61c68052a1570e5c02350878d0e43a283dc2bd06062682220c2bd088141d663c88d38d62320435a8b130d66317446986af1fff04742678bc903fa3ffc22b84aa9fff0c0c7ff8ff0a0b7156c2d24fff808200dc09f4ff1804603d46c74bc9857a0c0c5e44f3985c207f48de87db1e722e127dbc2bd0aa211027c4c50d18e13c3e78784169ec70aa41b44e93918e0f1c7494eff88a211e2779c4cb13492296198861b11493b1631982de9d5b178c0fa4ea7896e3a9a755c3810ae93a9e224838d09ee118a744c5c70ae9390e1968bf89c631c0c716c7010815138e37486ad09c52b1e3188ac685ef1a8c34a82f69c4b10740cf873e9c3f030401e8083240a141c93d886f0565379e38181889b67068c0c04d5d84de4a6479e82ae9a4700fc43c483787c6188c41b4ce7812e0802672c4bb09822e8a671c2c71709073e0e78202904b09f469247c58e1e3ffa22dc42f08b519060c98d228c0b0d54317459d886214a228cc6050a31116e139864085db099441241fb8b3a3aaa06ec1a70245002602a82ed0d4e1e6c06e90cd08b5001e0cd804b05aa001c8f79221244e002c0fd4007800e00243e2464180a219025c3c19104ba1cfa5c2c79b19c52c9e21886548caf025c04c865684db09b46d943ef885a0fba2cec3bb1bce3a9c09b83b71d5916662ce859880e701cc0c448c787620eec74447fb8c32185c53d478f978213045d3478b89822a7a3bdcec51ab9191e5ea8b85066a2c9a293cb2317a20cd45c044a194d2125651e833514a50db6283840a841b0834779436588961fec27041bf95fa2d9419a8bb082f72dbc583833517710536360916080b31c2430f867b06da3d8c02c817b077205320bdc059077205ec02c83bb1c4905ee384861f0cf619c402c817b0c8e1bb40d484a10a4d053630f87090ce219ec02c817b0776053474081ab06c90536384861f0ce2191402c83bb0cf6053416a8d2d1ca50536384861f0cf619c4322805902f60eec721818f0176339c672841b050234b4729814d1c6206941b2414d84ce013c030814d23de0eb42468495244e1e2c0fd81bf0f1e0862293c5270a762e1a1b6c05906da101e1dc83bb118d0db6384861f0cf601640bd813707720ec4838417b83de030c87f803907720ec41db90a880b3187c38486710c8a191c460867b1c3e38b40f78e9700b2135c2688d2d0a4e408c0d481ab034a3e247db9077008a05ea1b2c6ed0e0e14ec920417b816e062c8488ff1019a018413382d506ca05ec3918eff236e10d40b3877a86cb025493d861f0dda0db41b28407010538b670f861f0e1219ec0618e2d084a4292716c3c3216204dc83b4e1f8c3e1c2433d8e1f1c5a3d8e06184249c5b3d8c09b8e2c9ec70f341e290a09c5b0f148364e1f8c3e1c2433886470cf6191437681ef07a238f41e28e85170e02ec29d84011a5a3a4472684190a4a147c1b181a9034a120c73c8e1f029a38b2200c4011ec5415e27c84fb17cd41560d7816e99df1144677504b889212dc2325043a1a244e418f4cbf8e1e32fa81bc4cb020a075278bc6990d4616921e0c5b1078201626b7c4f506561bac0d78d6e893f127c78b43dd8d320f720dac167036911d623a83a0a06b18b42c1503381ee0464265813ea0531b9c30684fb0be1409e2e386b31c9524ee813894109e224ea813c4f509f22d724a6cba509ea2532725cd191b29353e27a84f112e9347e4c784f518f12eee68f84f509de2eea63acd4f1c9631d26a2cd45132613bc63a50218dce18246da5013866213d42f84fff8e0a19c27fec38d1b2934363088d0c9c23182c708485d8d6a2172326c64d0ce53f963c4813a9c1f1ae47074fe3840e0fe43394fc78dd60c9c87c43ef86f60fba7e2c0d5004534de1948d36961b2c343a84fbf8d4e16bc0e78fbe8f7f004c3df4fbf84f60ba41004fb58dd6215a7d6c32d06b93afe0ee82b088f3140c1ca84789bef37dc0114dcb83da3afa3bdc77b036900ce0198dca8fb71f6c1ba8002895311442544f9b8d6a352a7c8c4311f0527362ac89cc9d8b3e6c7c88ec49f53141423f4fa78c8a20da7cdc16d1d893e6635c81ed1d613e5e28184809f2b0e1c0294f938d5a13e42f84ec99f2605ac0b28ec89f273ae40b68f949e2f3c5c75547d18caa1f4432b4f159e2a059c78e4f179e3e059c78b4ec59d8a059475a4f9182d63e427c3c5cb194d3e16165836e9f0709fc32a41d383a608aa7b1c42d0ee93d5e36585e285af17d416b4d6b89fa35aa788c0111e210c8615c83209d67018c0308eb29e23007c1cf410f831e465c0874da5a00e0b54831452d8e16151a13ac52d1b4907360e682750401148e0578301857a0c0402082cc85bf188478842db85be0b6c0258522840f09f41034f4f823a0502587c50d161d1cbe39784769e83200c1618bc8899b1c2c2664d479e32008c07a82cc9007156c2d5451386060af46a3817e85b70b6c16f819b022105462898151235a200a43fc87f0c8e0fd279ec30122a93cee19585f086db0aa4388836c90531aa427d832f10513c4e022887882ff0c0c0bf483b80da20ec0fb4f118aa6105a227c0c7089e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49441a8fcb1e5a14dc016816d032d3d860d68f611eda04ac8234f6184ba3d941db8f609ecb04b409b8f7a9ec33e3c31e909a9e5708d401b81c519ce0b3c0d68789076e3b74793cf611eca04ac096907e9dbb3b74132825f1f863b5c818883d02663c9a76ed03904b240ec76e8fc9026620f47955039a0be3b9c7e88133107a3cca7b2c1ad1ec23d9412c8f6ca05700dc0e2917d19cd3d860d6826b04ca097c7b0863d205540be81c905904ca40ba81cc25904be40e27edd1871fb53af602f80651d792a6e0308a9aa30f1a9c1bd8fc4a2eb429c1fe8f009fb70fd48ba4eef9fb63bbc0b38faaa30b288c55d909785162f727e7c1a10a7d2ae614582971571312635586ad1891040e35981029e63018c02f80651db137de866847e9abf357c6fb4ee59dca3f3c41e8f30890f425c24884872119425e8478489212d460e3629181857a4b928bec1251b1d169e35985a682df0cac0b75179a2de3d1a8bad25f04a945c62808182a2df0dec670516d8dfa4a1c12a516b907a3cba7d1c95f12da25841348838836b414c7e68fa31dc614dc0da5169896e13044ff455b8d8a07142d2855b1e8d42b618683668833106c20f84192159278e51089bf0522278a8b0c165019202b4016918ca2bb1c5c2b8515b8dd62e32130c3ad093d088e0de82610445455e31285610452105a8a8c6a924d9453e0d18826a23344644a44ce799ce43fa7e2c051006a3f1253ec4bd098629f244bc89709f213dc4b6514d806e207a404c0a1012a069c4048852a28b45dc0c0513da2f6060289bd15506953e568bd818281af1a9c16680d717093b2e15e91550d4e11bc3ec4055808a071402a81cd057a45545c280fb0fb102ae05980ab1d95017638784ff0cf61044060805c890b12142438f7c885b06942168161003e374202ec41100ba102a708c42f0ee91fe62da85491f291fae19a87f91f31138e3558e1082df112c0a486eb09c61fac297816ea26b0cd48ae911a92f71ac42de86ce919b171c466897aa25b10bc1f34873869e09c44395127898625f2892cbdd15be3e6c4f25123812612aa88cd11912b932ee2288cba8f4313d43d0511d9972289414b8bdea2370cd41905119866a24d24a6c94d09f213c44a95117968a13045a55115987a182c61f510f996a182c6544e238c2218246524cc38bfa1a9a583c6990d3e1a9466140db81b6037206fc0df02bd125e359844d0a1a1b34711849682071ad458340f781ee040c01141b5831a06d26f6c6151bd923b630b88ec88e71414239497b89e225ea1b2c4eb06c934de3078d3690ff187c43f47f78e1a1fda82dc6c320b53e9e01b80ae9c8b140c722431da3560c72401c6c310051fbe31087ee9e47187c7d34eb380be3aca41cc6ad1071163e356858e9d27187c79145c38c16170a2c9c6b30b251f8626987e0841f03fc107422f8c3e08ba70ac52b1c2921b62e3886c9c5b1c4446041c9808207220dac0ad0369387e1278e1e9a3b13fc7168546961b00fc1ba8405073d231e58683b7118d2c3658683c3079e3a12586ce932141208e279838d09822c32406c1051de51f363e686d2863718ac18d46bb89aa454235cc5cb0d760eb42a481ed0b2d12662f6921d064111de35c8dca889f1ac42d9861910ad10264068476853f1af44118dad04fb09f420440eb88921acc26084f10da23474420883f0fd21fc48258dc90932113c018818f01d602ec3ab829e964f15446d685a504fa2c9a884c6ad0fd5440e269914499eb33d436748ed89ee23b26efc4c31bbd1fde35e87f69c1f15247074dfd865e37f2880c4cf094d43f638784ff0a8543c61c08d08a04716fc0f690229ec71c447b150ef8bae0c226e2c6151b8943b602c88bca1d732240a489aa8c6b32c465c8635196d009e02f80490156009a871c60b0c32298a7a3c3031a8e04048aa455d866201a427d90e3048911d62ac855d046509ee30d90128087010c23a41cf85f20bec13d81ce9e7709c4159809519993be60a483209947328c5e44e9d81fa050a38dc6eb05721c6a714c29713810c2e1858d3b89a234ea2d3c4bb1c510bde17b85a69d0f089c3e74d4387120e1c5f54c978c163a72103c59f040d24de49b890f064e243249bc32d065224da5fbc331065e2972431c3f71d0d206e02187d88e971bac79d47278bce1a1c2b6472181ae218a37cc51b0a7d17ce15e8ce11a8515be30b860d194905be195872102dd11ce23985030ade1354612456f88e613f421c84d5193911ce2398503183e13f421c8c9688e743ac2b784fd0a063be42f9870508e611c460184b10996147c5fb86b30a1a113437c86cd108220fc42487b90fe21d342478497161e05941d88f468df3171c37c8c148be713f428184391df115be8758d7d0a0617cc2b7860b183a077460a456f89fa140c606847108e6139c2588727182a152c2e3856f09621ad457780f3065e3cf45d047278a06300c35484e70e0a1be439385ff10ae1d2c34284e502922d5a393c5030662077453d46f98b6216ec2c18551183117ce6be8471096210e430684fd09ce1c0c382843b193643b4647854b0b8e0e1c7ca881310361be439385f307fe18cc0348677154e0aa44148bcaa1db13f421d8c9b0c1a342464985bb21da1ac4273833110ad43b60ee8aa6a1d7140c4b784fd0872265a873c32d048a0a441458a22a1b71c3c63b4d199d12) (ReplayFast.packedGroup 6 0x45548a08699062609ec0ee82ed0996088415180db02710a8e1b882050d323d8c3e8808b085e1e541b3427f861a0a8c13f836686e31a8c34c869f0d4a16ac7058f1685db19442f142e98bc616aa13dc10522821a9423d830d04f50a1e022881e83a70fd4209827903a509ee381836f035a050a13bc277160d09760528352849b1f848a086a5020a093423f84e70e0a11f426584b1008e3ea45be830d22aa1a6418982c10d4608e414381df03ba160c04382850b62097413d893f1692291c19880690c3633f4079427b8d521ba41748ac5168e24f452290d104f62102174c6b30d9a21043dc86a30d4a431c1ea837e850f0c348a086a5020a09340238b7d0d320c4c14385b104ba041423f84e708fa132c25880471f5210e449c8b471692143424b885508120ec40b28f36850f0c3408291410d320c4c5be824d0d4a011c135847f0e0a1a8c34f9155216e38b48a6867504ba16ac43682418482101c74b426b887210fc5a9424d96fa04148a0869906260b043528239008a0a14722824d04bb10e45aa424d96fa0c34082823922aa450435282c1008a093414283751c8a07741c084c504d61ad412e86d1108220542e38d191a1a30442b8861716a62d442a48f23169d09ae21c8ac0849b01145be9141058208e4126826b050b0034011426b820a45043528e450726097621c8b4c849b08e402284da8493289c198892284730afc8a041eb8a92172c8ae41d18d821aea0e4c505090106d606a846f0391067619a8dcb03a225ea0cdce3b151612dc5404197a0ee0eec7394131899e14fa089c65d0cc6417a047c0b1017a3b7a046c4d900a3309c83e40378eb234da00bc0170b8e07ac2e98a10802f09247c38a208017071401b8ce721fe025c692902b011e00dc87f8051038a06b404c800b0856339c04b8d250b420af436280950d4e433418180170b3e1e2479e830902663f1488391871f0a393c20687010b0602346548d4321420ee4854408f806e43fc3e19182811b092402ad0a9076242c2025d0af077242e200bc1ad006e43fc04c800b0856025c69285a10b3e071400b8ce680770474004401789621b1402882bd0606357c353910b0119002e01d83b700a200dc87f80971a4a0714673855b00761e240d686c50b36065c00583c31de9002e0058037038a339c6c7812502623dca005c03b006e1e240e28ce7035a43fc04b8d250d8a01442ad859b032e002c1e18fe6801700dc3c481c519ce06b487f80971a4a1b14028855b0b36065c00b82cf015209740058f51026241e2005c789006e43fc05481c519ce0b3c00b81ad012e349436280510ab6166c0cb825d0076063c086804b00be107c3918a9b0e7e49ac062800b0e7a1ddc3ce805507863d0a02ac0370f12071467381ad21fe025c69286c500a2156c2cd8197026201542498235103241b202ac131007612c401b90ff012e349402881c519ce156c2cd81ad0f12460c8bd915f011e3e840da8fb304720bb201dc113007604c409990728077044c3c4803b1df604dc775403b8226015400b803721fe025c6928051038a339c2ad859b059e02a402f803b1e3e3fcc6b380c7083e1c8c0cd819d1fc209347f7403b8226015402580370f12071467381ad21fe025c69286c500a2156c2cd8197002e0b3c054818f04ba3d447a18f2f083e0ff4017803b046a08e42498f2884bb063c02f80c710761c8c20f9174822700dc87f80971a4a01440e28ce70ab61e240d686c50b36065c089424d85d2357c0d041978afe02bc6c782cb22da3b2a089c037038a339c3c481131b1e04c40998eec8227071401b8ce721fe02a404b8d25002e015420d80510ab6166c36282cf00be0ec40898133026e065c6b28f1d018e1c8c0cd819d1fbe3fac7df849d0341065e20d818f0e46031c79b411388360b3c7f4818f0e46031c7a2813120dd015629b902b006e07146738d8f02623dd200bc037038a339c16781ad0f12005c8178493046a01540cb81130c7a04b4846825d20a5065e0cb825f1e0242cc7f9883d02663d420cbd0531f9a3b8c099916a80ab06b400b902f006e43fc04b8d25038a339c24981dd205e4a1c3628d8f059601540cb83c3214d065e12f83c32099044e7c5825f1ed1023e0e2803719ce43fc04b8d250d8a18f48de82e9230e04f2046d0cd1f9e309a00bc08f002e124c1db8f26802f014401b81c521fe025c6928ce70ab6166c362808f09360c0c7d3857f1a12175c0548095035a1e24086918322be3efc22090cd21aa044c1db801704ca097c7ce8ed71f8640b40b387a50e55005e04682cf0f123b740cb813309b23cf4295824d1dce3f448288f3307fa005a126c28505060a1c4f04197a0be096481d4113838a44c2047c051006e43fc04b8d25038a339c2c28197049a023c01b81c519ce363c098813320fd023e047808d059e122408987650faa0ebc1b88f46849b0edc12f819700a200dc87f80971a4a0714673855b1e56093494382350b361b1416781ad0f1209ac17485371fb63b9229bc037038a14dc673426b84be09ac41a8fcb209220f40998f2c832f06b47b0826b04be065c7b2863d025a41227b2c037038a339c0d68f6b0a6f04cc6c741979ec2097c1358051006e43fc04b8d25038a339c2ad8f2b049a4a1c11a859b0d8a06b43c484b1032e3d9c8de82e91fb604f20cbc25f04d602340d687890c7a)) (q (ReplayFast.packedGroup 6 0x3fd21a0cd2f1e1d0cfe484832f13c904fe5ac84bb16b9045e6728bb3096e2e92062c0c50fa9035608b82fb00160d0c06a813e860f37342608ddc85ff1f742594009801221da040c08104a90be679e80fb0cc10bbe01184d885cf143464942e183b228320aac2fb10660be2071c4cb1dfd03162fa80e280131b2c6af800f0c4e34240628009007701142a886c50b6200ec6e085ab058607f46e582850b1e03dc2fa8154807701142a886c50b6237541ce89c509b2309c6d6800b0686337c883803b05c204fa004cd5f1a1201141c886c50b62154406285ab03fa0a143658395184e1364005834301aa0024181813e818b1b1408e80c508a2132c25540c5823a1b2c6af82e70b62031468480450c4e0e744e2880303fe355c5668d9b20f50b9e684804507220b0c2a885b10d8a37c406281150882189c37d86ff1ba221cc1d191630821045608e86c51342218c17f40c59a1201142a886c50b0a189c16785b1060e1e5441d8dc10b5607f40058dcb050a369c28f8d5925221f6c1a080c506ae0bbc19f811505cd20ee3ca8d09008a1b1431385b1138a44ac26c8c271b5a002c1a185f28f2b342402285510d8a16c41ca839109b2309c2d581fd00160a141a180d51e790c1e3ca8d09008a1b1431385b1060e20ec0fe800b1aba370481982849abb0c1c3628d09008a16c441d800b0e220e741d190b7055a35740dd91068f2b16c436285511be23424022839105860c1c4d08347868e1e52705c32d065e24624b4c4f712d138261c2861b1171359652f832916752f3630c85e693bb2f342de89dc926f24dc6b28a3f86560cc451f4e05804200540f04be589f62f926fbc5b31beb172450d497189da25c2290c0950a4137c632585a4800b001418e4dcb8b1e1f524f9ce51187927c64f884bb13e536961968a489ae318a402e4d67884a04ea6b2c32f126d357e2e98d5e96e313ac2788b709abf171c50a4d53a052125c4b84d478e1e18a43384d438e0a1c0c339440989d21022691cd230b921704511455d8c36157269ec0e51b1d0bde362827104e60bda692c6e71949348e65485cf142934666a784f9132134363988d8e99fb0cbc7c94ced88ae2152673c38d0ae932ee2638cba99c71c3c27f8546830b01f42838184993f1c5487a41f5839a07d2631c501105e060c3c48b85a2ee04ea509cf111425102625d840897070c0c5aa476f8ede13925aac10522a92d4e07190ab05092d4623f8b4988aa114c0ed8b0783ae0a12562c2cd03b6075c3528e450f95159e2b38a9b87e60ff46fa4a218216072413180451b31069e0d384ae94330b1c14341b581820212006c00d0369284e0068df6942300348bc4023801a008a06bc00d01ad03de00680f6941b00347a349e1801a3a1a49cc00d1ffd23b60068fb690f300347f84863801a3ce2390c00d0e4103c600680f090ab0034724483b801a3d022f9c00d0be520d60068d22904700345c24819801a338a3f0c00d1e251f560068e188aaf00342ab47cb801a351a3d2c00d10f11e760068b82888300342204797801a3c62161c00d05851e560068e4e8f0f003467642a5801a0a923b2c00d22651d4600691108e6300343c3472f801a43ea053c00d014d163e00690cc8ad7003463144098a1a10222b4c28b1a6d159610e8dc488571acc22482b90ad210ac2b2856b0b1d15a6359844910ae1b3442087e90e3615a46e4472b91721a146da472381fa333a029c4f7071a11cc3418685141a014a35dc8ed0ea114b626b852c876715641d94037806e16a2331c21d0ee1197635a9150806f00dc40e463d8b7a3822113c00d044d18d610d8ec48b6b187c33b45a18c5a44122cdc6e921e50e3e1c78730820f00340838f1a8ae71c3c338456790c637c22adc30d0e260daa0f2c62d03c91516389836e8a6f112438d44db8892170a264c069048912b684e90190b16424a24ec6250e0d125e3748e04890f121c7c044938c22180434385728913130469e879688e7185c411446f896e1cbc0e9c4f903a510ae2b388b8883f0c9c88d4407866a0d7a1d7c10b1ae23ea2189cda51ef90bb638786768547499c6a442398c16354a0e9c4b71b91062e2438f7e805712b420b40238316450416086a504720414186802b08fe01140118c65103d00ae015818b04f6450435286990d461a7c11c87050a0611c42c181e1002a074c239427f84fe16fc2e58c9e84ff284c2da8a1883a7074c1f3842f014a08ac20b402b831645043528105061a09fc015847e84ff01142bf881e80570c34082827b005645548a084cb01b60934381836e805704148a086a505820c3411c802b1e2611fc381836a805708e4082830d22aa45043528699062600ac26482c10d4609fc2f185df0cd616ba13fc57f06fe43da015c02b06d211fc388857f0bc509360d6813883170414151824f041e077418691410d4a1a64351831304f60bb413f8e9f058208e40ed80231c8a094468b8417056a06b400b915506e2081426584b11bf609341aa813901ba048c2a2836b03161c0c6fb8381075e18d47aa8f0d1f7645847fc43af8d5239fc42088150aea336c3a587ca854709fc082830d03b609ec265914105821a8c8aa823906de42b4380870301b637dc09c8f130f120fd413b825484ff0414186915522821a6418981dd05da0dc4102827f0546025404c8e4f0fa10a8e13f8105061a) (ReplayFast.packedGroup 6 0xcb4197891c967f2d841938baa96770cbc1938944964f18ac65f4b218d861a8c2d748ab83b622aa58ec8570cba430a582caef09f624d22c6cc411609117e354854b1822117c2c64b1b963613c457c4b0588d613c45d68af9189e2a1c22b8b629607267c2778c7c95eb30fc27a897895e712f42618c30959b25242778b74957f347c27484ef132d0c9689c8324925b2afc27c84eb12592afe57984ef12512abe49884ef16152a5e57b84f116292a4615f80f721561e5a4ccc3471522266410e8b7095232a4410e8b5b09d22d72548cd51187d2a0e5d18f93129d26c63dd8a5f1f2625224c5c9b1131613b44b549b189de13ec5fe48639ad2218c27d8c0891f7040c8a845e78d52179c8a8876d0d061acc35a856d1605151e2a388fb066226c253fc32d151129ce07f85050305250e5398943065e2cea4c8c991065e2f02539c32706562552538c94309ea2dda1abc4f706ad297e6288b651762349c54440fb81f6114c33040d589d6035215bc24f056d26de5488d2716d903460a080d101b9241e5438d2716c51cae4db829113b11b6639584fb0db11bc613489070de125a62778be091f323e482b896892e325c44bc84f712d525c627c84fb17d11bc637886f704d225c47d14a39962a13d449840d1828603440a049f39faa0ec47eb49df8c2e2fa24eec69d0e0d25de72c8d6492032f042788ba691fb240447e48af915e27ca3eec6b10fb923f65f2897491f3415c4bb47019c161c044aa45b393ba16cc2e489de8b9f173c47e832d11f1246e51c891b065a255a51cc32f066229823eacd2716f91e563ea8794943f12a45914a178662294a0d1d14f0346034c1664a0d86522ce2502caef09ee2bf24f8c1bf09ee2bbc5d089bd866a2d5a4dcc80906d606ac25749a19e963004534498993120cb41938a2693132afc1948a2892cf259c4be84f712dd259e27c890789f62fba445c88b09f213dc4a545818b022bd427a8928920313e427b896691ff0cbc196892091bb237451a860b1471237630786191641232e87188dd179d2306020828490ef0c3443b456b9bca15aa43bc71106dd218e6b48992907738ac541860f188d07fe0ff8ae109f624a20ffc4f909ee249a0fec1ff09f207f2419cd4f1a3230f2100c20110ed200e0d7928c8fbb1acc35a8b048fab186c3068aae8f2b305c5758a731732115c5a7477397a6183c5304689896216ee08284fd04c631943a4441189fa20321e0c505021631943a4847a840308042dd43bda1d62e2a17fc3bd1cf1080617f8200871f0f041dc83c51d090cfe26584510a060e3c07b8ef284030cfc2088d5f00121c3c27e85b10c4e076438382010d2636b2208cd5f0ba600243448773097a131420889fe8ee7357c3658689067e16c42a8805d001e002449b8d7d0822040c60e8cd71b691cae4c484ed12cd1c061988a5e8db313bc5fd46d1898a1dca344c023067d193653884f3153d192e5bb84f3169917ce2f98327065a293a2f9ca6506522cfa19fc33f0b7717342e98a2288d732545e38b1b154a115c5bd44598bea1caa19fcd5f03ba16ec2618d5f08d61b2c00784590ba60cfa22cc0091abe11ac2088d0907021b2c00785d302061b4442087e90be613e4484441183b234242a885b10d8610446f8834b0fb61a9c22c88228be717cc2fac68908c517ce3958dc91372183c50045cf86620cbc4d9446b88d616ee2e989fa88d7357c0ee846a8b0313e4465446b8ba6130c3888d5f1a120e0431380090b6207641008dad0d321a4c38384e707460a0418682cd01ca11ac3f6821f1382287c69b89d484034a6432682008a8f0cac19488f8898f12f42618c2889571c3c36c44a997a232945568b8108af087482144118b620dc21bbc13506d50d2637586e714990d1e70a8a7f09d62a5a17cc3912069045601e80410311035e08e910080bb0e5481a40099706002201dc58f00b90026004803b0229035627b8bfe8077357c362803b001216c406a87010e0a1884593854281ab17342e98d5f0b6215442c183810d8a076415e849b0606077400489bd120e28144fb84f906621ba422580d51172432c37680d683ff279c27d890083fb13dc47f40d58b9a130c4fb403b8076002406a85cf0b7a32ba06ac03b0012035208ac5d301ab17342dd8a16818b45a44f8403b9abe07746af80090d9616c401d86fd0c42160406a80c5013208840ec81df05c233842c78c2709b20b92062c6c5018903566af803b0dfa23b2062c2251b5a07fc32a403b9abe154436280090b62160c022803b014a02641598221057a126c170879b00fe0dd418e80028077357c2d885510b06002436580c501aa126c01d40d5808a16c406a801f08ae416c2f9907b0dda3e0a06ac04505860e7408a8349095103166af85b10aa2160c02286c50d960e541c882c3018a309c2d584d903fa0a1418180d4818b357c2d885510b0601141c882c3023a0be422c849b01ea031217ccd5f0b6215442c183910cc100266af81dd0011017607b8dfa8013002438785b11abe189c460867b00ba370427e82f9055e150c2a384c70341017602e82ff83ba357a02ec6cb1abe003c00488770b621b14684804500ba007c1c8837706ea36246d682250be6002c3258003063a46cc1a38b1c80bb154438786270b620bfc6a386d900ba191432592051c190d5e26084b717e10d0e7838fb902ce))) (q (q (ReplayFast.packedGroup 6 0x1ad41c08c111bf61a7437390bd1556273c7058b0322a1273e27e81051d162cd201dc10509fa134c24083971bf6114c0eb803a9157080435a810509fa134c2408381182237ec22a84530dce198436cc1051bf61a9434e869709fa134c24087690db222ac10088a71c1645423b4c4d3144111b60198e8e84d70414236874904d50ebe19a927484d703ac35a820108da09ac5db81dd0dce0ebc8a8860f0c1a3734488890f14810ebe075846d19ae09ae08281dd0d6a080436788410ed21eec37386cb075e1e341e0850510b20e041ca800f028a062455a841f00ce273c13583ff19fe0f6452349199232183c6748a9f1496243e0d7876a88db08040758a731aa211b472a820101d6243c5398a3f1aa211b448cc6e70cba29c437386a908ae0cd454f87a1123111b6082850317ca11b47cb847b072e1154583446d9aa21ad4367810517ca140c42087bb16a20bdc562846d025e075c5a98b1d828a107c5c04a73921e29660758201147e1ad410086e71aa2336c8a8860d182928fe1978ba3133d243e35a82011c6e243c50f8951820a333a487c2010d6a03ac71b8951121e1b9c10088a705561972487c0eb0402243a4c3c1db0b1d243e35a86cf10821eec487841f028a29ca4a8c6b501d608043678841102a0c9c48789771b1a30c2487c505020a1ad45a8838118222e023b9c2010dce259c32e467d8d6a1b3c42188410dce1aa43069029092e197427989868c9b131425e8bf089db183441440d581aa2fac2768c3684d709ac5a5454d897a26042778c5885a712f42628c5e8557192c22b864c81d71ad4075890f05560b4c2a686e704021b3c42081dd14ca25745d88a3f1f2516ee27589508a9b134c2dd42d38d6a2c741558d2904021b3442080eb05a634241c08bb117721fa40e9895c85a71ad469482010d9a2104373895d03ba0b4c52c860f0cf90b4e35a82010d9a20fc3f888470e3a1b9c2a684f90ee6215c169891a8ee708041698772963b0aac313890f09a6253e08282630d3a32fa487d0c501d61b9c35a82010d521b344208847107e1c743f882ab163a25344ec894f126e45443078a65121e295c23782d3070234243b949d983ba0aaa2a6cba90a9a276258ec1051776357c3738201176e2c726afc1dd18821d261ca8be50e92011a5dbc1dd126d102e1008bbb218a2edc10086e708162c725dbc94317471bd47134b93926e4542599c6b513bb08043c2440b8c162f42075c0eb0dce1ad410086cb08160aac4ee80fd001e2ccc6678a6522a213ac5df42f985f21982599c2010d6a03ac15586cb001e102c4ee86e716662e8427b9150966f18a487e88c3069610b40014b358a02134c0e48d6d1acd2836280818900f2333c88184d31b320722205c0eb0d6a080436782ab069a277469480fd177221043dc87e90dee37241c08a0d0c5a14040c1814508160f544278bbe941b1bdc42087e91b9214040c181450f722e4c6ec8ba093bb2ec41a6c50101fe134c0c181c919a60e646b6834c85571ad410086cf108208e45e841178d6a1e12075cbcb1abe080435a89dd022e1b2c50680eb0c5a003c235807d0556112421f8bb688d710fc2354a0d8d96003c21f8bac8e6b283452e40eb9abe080435a89dd0dce03ac39a8be103ba310239ac6e717461cd45c740eb9abe27746b481dd166a07740b180eb0a1a2cdc1948a5a9ad307745b14d6580fa0aaa59acb35065229626afc20113ba045c5e88d518d6a38da4eed0c5179614143658d5d001e1c546a883950c5a277439b4d5d9a9e2f426acc3950f19354621c843f1739353e35a8d37840238da697c4e3164511e635a86e722a103ee23c839501f63e5a68fc60d0cb9277e4ef8a849a3326ec7ae8ab386fa2acc1ae49bb937628744e982911bb5277e1be833516c1276e4ef8c46850f0ebc14349cb93b627644d989cb06522f82235cbad0be611aa1d7c3af07261e72480c901187133963078cfc99c30e4c3cb454d8a9a07b41d68596992b18ac383834b0a4e36c2627c6e7198e2d7c193865c850f042c14383ae95232a4420f4a658c1e18245324c49887e29ba620c60f0c1a29523eac7d5154d11ae373820114ca11ac3078be0966718243068b9c92ab2ccc10e8a568e031c044658f9312a930e6100897722a130c6193832d14812cc652a83291661116630d84f7070a1162614cbe9092e30d2169c4490d6a0b4a0ffc6e703fe17c4515c60f0c1a28aa522ccff01e60c9c5224b5b89e61972541c32f065a244a33ecb5b15050b4e2a6867d075a165c169829a92470cbc193892297670cbc196890a929f29644a78bb30c1e404a60bcc3914992a460b2876a85ef1a94548426f84de0bda029c4c100a509fe436827e833b1ac40ce4b878d022e1a600c6ed1ae914b6280852c97ff147409842f98aaa0be25fbc0611d790bae3548c4881b70bac06d4be588a63912155c4f1055524e636189388e4f1aac39348a589f622925f0c4f121b105460cc8150853f175c14f4b878dde421a133c0b9170d001e133800697a712f4813417f857a05fa438c8711d652f0683883b120ed2db65b68331065225125b8c32b12152db6526832b12392d8e53f8a5706522cca492c925066228a24a9cbf712a52d6e52c8331129d2cf65ac8a6306522cf25acc32d064e29324a5cb5912960cc452a4b59865a0cbc488495996b2298c198895896b3) (ReplayFast.packedGroup 6 0x9163658327065a30c4524843d001e17ca0a7d0d110821eec3078ddd14820cd420f876b0b1a3504225828c806307740188201029e08fe6a8867d1829053e018819b04020cbc6a8899e8063077410080c5228e00c40a786b51a6e30520ccc6e7198e22aa0a7c6e70d6a18340fe865d09e638dc61e4031818a066c35a8d37064e1bdc11f8c1502c6434442087b90fd231f42258d49003637641ec84e1006203240cc814e847f451c62541fd8dce183427b865c83371b9c35a8201033631040fe8cdd126e215a0fec19b1882031437386b50402451c366884103fa215c09f8b8f09e62e920fec19b1aba1b2c598800f087617ca0cdc1dd1ab904fe35485f117c213dc5ca40fb8dce2e945c7860d09e64542062c23f096204fc06280fb15e503ae07e882f0306334c7f240c581d608fc09f86b504021b3c42086e7033607f4062826b048a12dc131898119ca2a32131c6e70c1630442309150848b03ac11f813f0336312c35a80eb040208fc09f819b03fa20ec68740c5840203ac11f813f018a066c0fe84b10d6a1b3c420876701fa20bc67180671556439c53e41fd83fa182c26341fd8e461ad436788410dce07f48a88245096e33f42308c11130109167178c4a83fb0cbc4be84b71309066e06284b10dce1ad4100810504c63e5c34e83811822066c4e78e0b0a9a197485e8aaa833712c413184550d4a1a7434b8f9703ae208a062c4b10d6a0804367884b0eb621043dd86e703fa077407d819b065a183c69380c50cba4a342998b5d096e2da20fec6b503fa1e1445741fd89621ad40828f971a360b4a09fc23f048a07f409f8689068e183c3068ddd096e29b21a3c0eb047e0914258813f06da07f4344877304d70cbc1968a83096e245209fc245047e1ad407582010d9e21043dd86e704d6066c183832d1a4e19741ab813e84d707f411f84b104020f045db867d0c9907f6122823f09621ad407582010d9e210437388a704d60d1c1b6846d0bd223f46ad81fc88db20543738cfd0c950db628080fd105e11b40c143478dce080408286d909fa3a92135c8a704d509160ee823f0d6a03ac10086cf108220541b682b5048a18ac3788773065e0d1c325c4b70c962582378c6e70402343c36c462b848a1da411f86b504021b3c42088150b52131a1b6c23f096203ac10086cb0c560914754894f06da1bcc378436d8d6a1b3c42087bb0dce0db4193841f0cba182c306888502922fea1b6c6b50d9e210437386a906da12dc49e832f205233f43058bf28c973ff44c0436d8d6a1b9c6639151065e343c4ba426b8d6a080468782d2848b08fc35a82010f0a0b4a0b9c97d1512315437986f700d60a440b98244847f192c37986f7047e0db413586b501d6080436788410dce1c6c27c892108ae26c238dc6b504021b3c42087bb14bd192e11f836d04d61ad407582010d9e21043f487bb0dce24dc32e860f14be1c6c52984a9152917a61008ddd15064542254ca91209508fe0ee836d04d61ad4100823f095213e471b899e89531ad471b8c4a847f0db411f82010952192c2f4860b0c1232a22f4c6b50d9e210437385e88c9713fc38790bd022e149c1a58c951b8604dc16844a986da12a407545e9a2a208e44a144a98d6a080436788410f761b9c08b89430cba183444285e917f6052420f43958c1630521b6c23f04d61ad407582010d9e21043f487bb0dce140407e8183028a107c1ca8ccf166e12a431688e90c9623641ea836d07022d9a474c23f01fa0e542808183105e2cdc66780670d6a03ac10086cf10821d9c37988e909d6439c54e48e98de60e5411f80fd0a02060c59b8ccf105e019c13586b501d6080436788410ece439c54448d98d6a080436788410f721b9c325884f153233fc54e464b8d6a080414e8a7f22a112a607e8395199e08046a884a8872b03ac35a82010d9e21043dd823f01fa14040c18145083e09ac425875b0dce1b2c1ca800f03ba2ad432586f711b2035414b89f106b9192e35a86cf10821fa4522915116c6378461845e98c1618345a64395847e03f42808183028a09ac35a82010d9e21043dc8e37182a31f46ec8c4a847f09ac35a80eb04021b3c42087bb047e0e540ee89370c9624ec22b841f0ed617a40b484f1122d192e35a86cf10821b9c8a8860f0bd21c6c474860f1516192c52448e9835e1dac529471b8c1e243448a864b889216322f4ca431226243c540453782d2244a1cac2010a6e1ad41ca45378d6a080436788410dce045c4a191510a6e17a45b58981121e317a2f4c4491702163635a86a90bd114de5af9115121e25d21cace3710650d1e197897c847f0e5413586b501d6080436788410ece1b2c39185370c96003c2c686f30dee0d1c4cc8291047d192e29b820101d609ac1ca87230d6a1b3c42087bb0dce1b2c3548c2f22a24084307800f053a293c32589b68a6f0e543918d4f143d0e5613580eb04021b9c1ca85370e3622ae474865c8e371ad410086cf10821aa4307860d1bba29b4520864b889217a682185e90e3514de1ca8c2f01d50e560ee83948557229c37386b5040235441558c38872b296413586b501d6080436788410f761b9c35480fd072a353c325841f208605140c184e70cba313c30685e90a6e2fca325c6e70c96347c5a6439581d60c9c35a8d37170109ae075826b115600ec08288ab09fa134c24083950402)) (q (ReplayFast.packedGroup 6 0x3292067cbab096e1aea062cbd900631ad410086e7018a00c40cd86cf1082045c0c680e901c6033c0b981fd0c1233f447f865d04c713ac4c741fd818a066c08b818d01d200c407180cf02e61ad410086cf10821b9c4d58c1b19f905ce35a82010d9e212c3ad88410ece1b9c541829d02e61972067c0c5019e066626780fd18c5033e01880c501d2038c0c681170d6a066c10086cf10821eec24186e70e36033c30482ab087e0662067c1630d6a0804367883f0f662104146860f1b42293c26080ce81d3066c0c68117155608041a386b50d9e23fc0fe884101d2098c69b4347831a00c4062850701fa0d1c062819b0d6a08043678841022e06348a38aab0f761b9c38d8c2f05572f843ea428d8d6a080436788410f761b9c2f9890717c22dec6938aa4831b07740c6426b865e0c9c4a44169883e05a4155418d831a045c35a819b04021b3c42081fd13ba03a4304910e81d31b9c67e899e80df03a403741fd8062031435a82010d9e210440a903703f9063601886b50336080414641178d6a066c10086cf10961d6c01880c50906045c071826b031a24dc07d83570782125442e8aa70d6a1b3c41f87b310821b9c2608be1035e033c48643c192262a045218395835e101a1abc6b50d9e21043dd86e70c1e349c49d865c831b045c365800e819f1eec19a841f0ed606343dd86b50572107c2c682dd019e112c3d742ab837e0d7a135c1dd022f066c01880c50dce1ad4100826b022e03ec49b903705564544305860f10761e2c48c42ab8d6a1b3c42087bb107e1b9c419893b05720cd420f8d2708be14dc42e411784d60aac062803101f6066c13586b504021b3c42087bb0dce0d5c08b897717c22ddc6938a9e86af03148a3826b0e350aae3058e5484d700c406280fb04020314018819b05561ad43678841102a40dc1ca835704d61bd4305852710ba267c0d78c8e84d71ad43678841102a40dc1ca826a86af0804373831506ae45421cac5a9106509ae35a86cf10821b9c67e865d064e250c135894086af182c62542ab8d6a0a3636788410f76141c03e824501fa2c740c3419b8062031481b89d903360aac53289370dce1ad41009151051a2ec2155c2010d6a0314018903713b2066c07d894d126e1b9c8a8860f14d1066e06280fd0336133c631419b93b21b2c01882ab001e299406290370dce1ad410089cb0d9e21043b3835703362f8452e8b390aca2f1a0cdc0c5006240dc4ec86cb0556003c35a819b08d606621abca57175a2d8c4aa8dc48557031401882ab13b240dc37386b504021b3c4208b330e022e9a155c9d90062031428380fd05560d1e0c1830797fe0b4e00881608557276446580c5006240dc37386b504020aac6ad89ca8557232c480428d89f216ea135c4c11c6d09163298c10829f112c6b240fb899e338a018c0c5006203ec11f814f04d62ad437386b504022e4a11fc4cf0a0203f4417818300662e120a7c031018a104407d814f126e241410086e7183a19720a7c70f099e3a0a07dc1dd01f504fe3068d5281f71ad407d82010d9e210440a80c500621b9c208814f056a0914135865d065e08fc09f426b8822259a122c031018a104435a80fb04021b3c42087b9102a03f48b8814503fa091435a86cf10821eec0a2841f16ad09167fe8dd918f907f62d48c4a829f03ec10080c50062133c3738ea9029e09a4122865d03fa0e52122c6b50d9e210440a832f047f08fc4b7414f818a00c42678ea9082203ec10086e7198e04fc482865c827f0cbc08b897481f707740a780fb0402091409f888a848b221c23c414f83ba04fc07d86b5040220ac40a814f047e16a45cb423f9ffa250a0a7c5a9174d04fe01880fb04021c7c07e9171028a21043dc8ba11bde2ec207dc03108220312018c0c50dce0804018814f01f604fc11f8307113a197211fc201098a373432e84e7101904fe09f832f065a131448b413f898a254a07dc14f0062031435a8201228e066c07d86cf10821eec09f824503fa08fc53742459502349c5ae413f8d6a1b3c42087bb098204fc535823f9a4e445a07dc14f040200c4062914703361ad407d419b96c613040ccc735064e36920a7c031018a1b9c100814f0332066c44e865d0c16183411f81dd180908fe26081dd198d066e10084b1020a077440689e909ce19f41c084e3182906660a78031018a1ad41008199065e1b3c4208815033608fc4b989651ffa07744c8423f865e130408b81dd12e9066e10084b1020a07744f483811822250a0ccc6b50332045c0ee878e833312c408289e9070207746088bd0829f03140188201228e053c0ee86b50d9e210440a81990336098c0fe8c04833716a461e4199898206620a7c1dd029e0c9c35a82010d9e210440a80c5033608fc12285a9180909167fe8b76847f451c4ee8c3c833700c426086b5018a451c4ee8c4a829f00c4062914703ba2ccc3c7413f8dce18345ad40fb8dce1b3c07d884109823c1409f4031818a1b9c35a8201033600c40a78937047e227460e8856847f1b9c35a82010996041440689e90e0a1c0c273867d047e215c3078dcd156a24440d7875d0afe22b20a7c031033603143738201228e0aac12288ab0402066c01880c5228e0aac122826b21a220fc3d984830c1e37346ee8ab5148226d415c8f99029e1e54878848884d71b9c30681fd0cba13cc540845716b9) (q (ReplayFast.packedGroup 6 0x38e07e850516a20e048a380310402040c6088b2280cf2b4c0338ada819f187407940c58c161834574406795b2014c56a914715ae321425d83871c9500c60628067019e066c0188b24819f0314088806700621ad410086a90d9e210c4c580fd028e1bcc37b8e711851031606780310d6a080406286cf10961d6c08b80e312b2346208bc067022e066c35a80c504021b3c425875b0222033c01886cb001e03ec751818d135207cc0fc8f5d06f907e635a82010d9e21043f487bb13a612a4500418d8d6a080436788410fd21eec48e8a85149a12a45474117819e30740678031031a256408b418d8d6a031410086cf10821fa40888067019e00c436580fd047e051c1b684b1001e2ad40c6832d19fe1ba461a845917f9063653a8a851bc22a3a0a3cd550699044603380310222051c431819b02d32bd427884f91325051e06780310222256403386b5040205a406286cf1082212c3dd875b0336063432e81f916f22a8c19a8147063d07e635a82010d9e212c3ad81fd03f213044d481af251a1dac4e941fd949a0e5448e41f992f22a1440189f4833704143a44169819e00c408889590d6a08040b486cf1082212c3dd875b031a197460b8dcd066a0c7c1af835d035e08ec48e418d8d6a0804367884b0eb61bac1a4894516f206bc94689d282d3044401880cf14c607e44ac86b504022ef48a8411180621b2c03380cf0d6a080459e80e302221b3c425875b001e26ec5598335149a2de429a928c82232f1427884f3175635645cd40e3819e00c459e80670d961ad410080e30d9e212c3ad800f1a31038e0678031167a019c36586b50402298c5de91510c2a003c5eb4067819e00c435a82010d520314367884110961eec3ad806712b2038c4cd8aa902222dfc19a831f0e96051e11d835c822313bc63d40e3819e00c403381470d6a031410086cf108220540cd80e309ce05a40fe84f90221038e01880cf00ce038a0b4c10509a63aac2404067828e1ad406282010d9e21043dd80310a0203f40c18145083e2dfc06286b504021b3c42087bb01fa051c2808183028a107c41780670ece033c018818c828f1ad406282010d9e212c3ad80cf0062051c0b4899b155232340d7928d141d038e4ac86b501c505a64ac86b504021b3c420819b1a8a05a20cdc619156d05a61008d38828f1ad406282010d9e212c3ad88410f76033c01880fd16b2051c5bf8d2515520cd420f831f06ba051411d915109ce060a0a3c0cf0062031407e86b504021b3c42087bb028e141c0cd816903fa13c45bc8be3083d07f635a82010d9e212c3ad81f393be27d20b4c031019e03145ac86b501c61bbc0b440e38402038a0cdc0fd028e141c35a82010d9e21043dd8767102a2f9417b9263170e05a4379857507020624240806710b2051420f818d949a362c4e941698d6a080436788411c862ada0a3c8a716b231d408bc2011afa1972074c6cf1082210c40a872681c72e1c8a840cf83ba033c07180310d6a080407480c50d9e210442587bb0eb600ec59d8111022e13e40b48b60822f00c4652803101c603141008b3b1afa19747118cb5019e03a401880e3018a00ec6be8b3b0d5203ec6378c51171212dc2154111806226a2074c0cf01c608d401880c51676045c08880e90d6a0804367884b0eb620fc3d988410fd21eec0c68c3f16f20ae419a841f063e3ac416e835f0cf2051c11181650f32412c0f9418d840206bc7ae885c82232cec35a82010d9e20fc3d988410f761aa44cd89791326251426084f10dd60ae419a841f063e3ac421582dd0cf20334111926f0221045e35a82010d9e20fc3d988410f76041481b88671352045c5f2850316f22d4417b82b9066a107c1cb82dd028a075c086858f16a5045e0d7876b171103a627c84f5187d033e0ee80cf0062307a067c56f0062307c06782010062038c35a86cf108203a408b832f12e219743438815194a42d46284117902a25ac4cd89790c2e339a074c1dd01d205cc0ee81170ade307a08bc32f0d6a08043678841022e302460784f51a71045e19786b504021b3c42088430d5213ec24b8d3918f503a635a82010d9e210440a896b03ba266c30b80e8819f07740188b9b179e185c08b80cf08222eac1c686b50402342a067c11700622e6c5e786b504022ed4067817389fa04145a88dfb08a6076c1cf411780622e6c5e786170d6a08045e284731756045c5da84cb020a27a41c08d0a822f00c410086b5178a185c25d86cd10822054074c3870ae9038e01886b50402031436788410f7603f4071850700fa061c0a2841f1711038e0188c1f0d6a0804367884101c600c407e9171028a1ed43f486cb01d2184c08b800f1969045e30b8607056a32fc4ed8ddf18f503a60ee86b504021b3c07180310ed2314442088150402339c65240e383ba00c460f80e3228e00c435a82010d9e210440a8117191a30fc30b838d01d1045e01881170c2e329208bc4f301c6451c01886b50402045c2608e67167e454208bc4f301c600c435a8201022e451c35a820116c22cfc7da40e383ba00c460f86b504021b3c42087e901c600c40b98c611d4e32320b9c6b50402045e2398ca481c7077435a82010d9e21043dc88150062038c61f8be91856276c6238201186a431c1f9857481d315d464640e38a0a03fc0188c1f0ade2d441c086b504021b3c42088150aea) (ReplayFast.packedGroup 6 0x3940ee81fe83fb315c0fe84b518e5087e08881f9096207cc0fe89ad096207cc2ad830d0a8a0a0409f80e5026606ec0f2889718ae07740ff843b17e907fe22484650fda087c3048c25157a0cc426441fd98ae26b427c89d10b8632aa0fcccb903e70c342a28cc909ae06b40a74111822237e464e417588723082088c30d0e1a04443fb808b1a7e05d46f5907f1cea0efc83c4175822210fc186870d1a7e1fdc886830d02ea1ec42bf85dc82eb12fc25c8c2c82231c3418681111e7a0c0415e86c1026604a41b781bb05f648140e28d2d142243bc3ec80af04a233042068508822304444cb8111087e26aa088c11102ea0c346c185d70962258c64d8c67191e136c622417598b60c346c185d70d7a1c340d18175031a3e0c0f982cd02660dbc0dd920510363bbc29889f283e71a9434f86a31f7d06667c48c88832f4a642d74111861a065c34c86d50221065e386830d0dba1774386830d03ba033a0c8c8e31bae20120c6c0a5243105d60d5825d102d05ce3558c9682d32f64071c0e3196e12c4011830d0e1a44fc8a18d3f028e053e18680d10ab5051e0a384bf096a31820a3c73b187d038e0718cb6827f068c902877a81c7038c26a827a81c70c34071910d1afe1a64088c2cd026603ee736819681c71c3418680e30fee17742bf8d3f0f61038e07185b109ae32d40b4913f087e318461f8c8d0c2203e61c485f70f01038e36a870d0bae038c075c30d1e7a0af40ec812906ee03e417d40e38bae1c34186836f07f244fc0758b2918da32b40718a1c81d7135c075843f141103ae386830d06de175c1fc84d7227e31bc21f8c911632038e1d681ed200d033e1b78f3b06d5031646486ce81771bdc09f896912bd01ae4be84ef1875019e07f8a0c80772e541c68ba4806300ec0188b2a807700c4062803b00ce24b201dc0310176031401d86e70402019c0ee81471476033a033c067033201aa067c0f309862bf205dc6cb00ce00ec035800f018a00c410086a9017603ec0a381ff10821b9c35486cf1b7a234c51e8aef126a34241ec8381114902ee0ee803a80d701ac0628031125a02ea035c0bb006201ac2758b1280d7080405d84e70076019c07584b10da6212c3ad88470e5a21043b381dd02c6033c062852b00622b5457c806b1459033e05d80c5007600c4365800f125902ee05d803b0dce00c410081dd028e033c51d88fa819f080401880670076031405d81dd01c60444067860f121628bc53e846f0d6611243668381107e34243f88a370d6e142c87e40cf828e1b9c067411195e228b44948ac30d66183c25e90c081c7051c3738a2b01c620e456b892b15c6130c41440e38dce2b545788ae1125212f427640bb8076019c373803104021b2c28080eb0962003c0ee8a3b131203ca035c6f710b60a446f6806b06ba18e431b80bb0322227c3de40cf898603ca062c03b00ce1b9c018820100de07e40cd81dd082228ac58288fa80df451c1a6403b8062019c01d806f018a24b427380fd03060c1c3918a04818b00c4591803b0402152c37980e280df139c2698411020a12041c0806f155e2f4c57f84ef125501be20889ce807700c401d8b23040221d201dc2010062019c01d806f019e045a037c0c500de2bf2062cb23022e140407e80c503061a1457e814515de3ff4409913b21ba234a071c10321d1033e3918988818b152c06290e880df34bc591838d15dd00ee03384d309fa0414240838108221b9c018820100de00ec46e89cf028e179a037c4d309fa0414240838108221b9c06285e70ed205cc0a34067819e01bc033803104021b2c0cd858103ba003c58d80e30f46210c57d86d281c7038c2788ad91466198c56440e3945a2b543318ac2819f019c01880e3040200c4369884100ce01bc0678767102a16a456d89c7146a15a456540cf819e038e30e90372185033e27386d3019e21040828951102a28e46ca838116a1033e3798e27152d01be03380310d96033c0cd8afb0062080403380cf03ba26240cd83f10dce1b2c36980f310822124425860f14761d843a6875b145a28a444788911466003c48589af035e14e41b0835f083a067c05e82890e7e1cf40378a27029228c2067c18d01c600c43738201029e044430580ce829f038c01886e70402053a037c1af02ea01bc0bb418d81c6019c01886e7040240dc861814f81e6182c59140e380ce00c4100898901c6053c0c684c115b20c9c564418d95aa0c9c561414f8da6210440a814f0b522c520a7c6d3108220540c6814f15be0cbc11c8930829f18c46b2814f0d0a0914585418d8b522bda071c067206e1bd44a880e280cf00c40c681fd00ce00c430e4067840200c403381f30dce03cc0ee8a2a83fb07cc03380310dce08040fe810503ba28ac07984b111f627a41c08223098a2b9a111c6e70d5213144978a3316120f6445241fd8dce1b2c8a390c301e61824306800f15d907ce0f9806683f307740a341f3806207744c440678062019c0c6cae51b09019e3738031018a080403380f30c3a080401880670dce031407984b1020a23ec4f483811a5d051e5d9892480cf019c018811792462b7a071c0310402038c197892b125e169c49840e3990a102a033c067040200c407e80c50dce03cc30e80f30962451c0e483810bcd019e0188989040200c4033832701c62b0c5648acb00a62b02088c8df15ed))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc37e86ed00061f6c10041118bc607fa080c02b227e040408881d700560c0428982bd1c6621e2088c02b0202144c080802b060223b40578bc882030c340a3871106de051c388830d0056040416686a50d3204440e5c18d06d5065e2bf85de82230aa438889b90ec9040601181470202044418682a90082065c0ec87cb072206420cbc5df04b9051e112811180561b0c18681470e22065c16680410222081c00e81cb042a16ac335836e832f00ac36183710d461c441b7866b032d051e01586c3061a051c1668041040e07640e58222840f0b2439080f510a90406080802b0a2600ac08082bd06023cf47198bc901ea07141424101805644fc08082070449051e1b8830d0bc615fc0c84101861a04041668207004608fc0ef81dd06e2051c0c8423f8bc60902080c2070202089618685e101f50406103802b01ea040416486c301e2215400c872f04470714174421f8cc237043828c64842b1b0c07885ae840f21dc01187110a12358c437839b0cda07f20ffc017054107ce19880691eb104fe0f983c7027d07ce73b83bb2109006600c8ced050903761e383bb20990236376855919dd00ae0f9830d03fe0c340f9808d00560bbc07e830d03e63cf416681ad05820d9c06e813c83e700ac103870d03e5081e103802b05de1c4c0f9420780560c3474e41f381fa07ca015c023005507d632281f51399068e32283b2827f0ec473c410f839a081c16f408b8116391a056d20506dd012e022839e805700ac11f802b021e088c186878906aa34fc0d6800b04421c4c29084d9184e02b4025813f0ba2173451240ada172310c784905d204a3fdc0c9841d00be096c02680ac821f00ac11185e30056088c186810e819f407c1d8901c80a3273416f85de805700ac067822501ea0404186871100a219441b78d1703461f3c3eb856103c1068e10f81fc819f0144015830d0e22187c0f9836f008203d43358d17019d053e0ca80ce81170eec803402b861a00ac04581ee8057022c015805109b230042a28d17029e154c3108b730fad053e045802b09b2014460080eb873607f2067c227082d00ae028830f1afe360c18486950e1a0c3c62d80eb019e063468b8625005503ae187870d06dd022e02886ed061a03ac1b790ad0e1a178c2f0808b03b207741a28a1104561f5a075c30d00a21bb468b814f01d6178c2f087d703b2077450881a281d70c3462d87f701d5053e68b830d00a21bb40a785e30bc213643eb81d903ba1c4c50880ce829f345c18680510dda1c3462d86d503e603ac16485590bae1a9c0a78215019d053e2ac86250e620dec209405180a2053c11fc30d0e2234fa112c71103e70c340f9836a829f0c3407d830d00a21c4469f830d00a21c441b7830d00a21c441129155059a0b040a7836a844b01441548041028e0c340c841478afe0662056c0ad233d044e186865081c741a47bb82d520190146071830d00a202360d6854480a3038c1118051028e13641128223035a08840468097013232cc32a8112844b038c11185e1061a002c110823f0471088e18681fe82d31f7442b40e382d2038c0f7416981c605a406685e282d301441aa86cb02d1038e18680e301f5066671f83a081c7038c02883550afe3d5c0b440e381c60c340cc40e3861a12c402885b101c61b2c7ab84d903ba151490285a112e22ad46be8b6d10d6215a10ac30d1e7a0af4291812905f5080620a83ea829f03741264111a53245941b440e381c601460888051029e023618682010d9606b42a2808c829f04447ab8051061a1b2c087c1ad0afe151461384d901a341cc1d8906e81170c342a290ad09b20342028c111029e022c08781dd061a08541868050842b15142ad82710a7e068415941a381a2088c1b3410f829e022c066c57f118d022e0a781dd061a044436584d90a8a156c13882b3011602541a9408b829e077418681110d9613642ad81f301ea1514066866122520804112808b03fa0dd416c40cd829e0c3408886cb09b2156c0ee854504e20acc04a8ccd029e077418681110d9613642a292050ab609c4159857d0afe441455a85e103be07cc07a85570cc202a404c81290592039489487130962080437382cf0d8a33640d182fb03c60684422837f0a86111c27380cd0a8e44244fd40cd8e26150c2738545050214ac1aa80cd0ace08543c887e908ca2fba066c3c71c3a2b3c08780cd1f623e7c2f78fae829f04441008f5705420c34122814102860b24020826f0ab6053c17887d91eae2bcc172426f861a09140888f5700a308043658050848b04447ab830d0d9613642ad81f30082091412ec1e100420e840fe4245861a1b2c26c871304023d5c15090e104830e6c0cc422583ba09bc1598cd9044908fe79e82bd0d8a049417d422d848e08b211cc097012a030c1a990ac8447050440483a4843f1f841ba81d9074107fe3868d3e82df1ab40b741f3859a036e06d813881d71c34075915301a103ae2ee81d903be077413882b30f96007c04a920503e615f42bb857f0e1a1b54075919d0246330409c82c90d4e14241bd840c8373397c1d88e60816702cc0dc41fd871e09020fcc31d06d1079635086970ad506660cc83d1078a39aa0ccce73078e41c2089c1132176197c82e413f8332326a088c111043e07cc6df830d0a8a156c0f981f903fa0a046db81e5112e315c4d68c73027e) (ReplayFast.packedGroup 6 0xab2009c9cd0ab2191431184ff0e1e08bc33b822b055e004c00e87a7042a06820dacdbd0d9e210440a87e9108e1c74155837f10961d6c1c781b5072a2ac20dacabf0fd200ac08b8331153a270418086b9073206d2198c8151c86100c1984391a122164480b438f9b7a1b3c42088150fd2211c38e838f06ff36f4015811706fe0e841cb83908743296c53089b306021ae452b8399a06e2a52155c5630d96177c08b802b1a8e12ac6b88937069633cc429845b03de08c425882aa872f173c201891a872b268c50d880319250e4630c89e508062e1c4ab8d7b17850e3e51e8dbd0d9e212c3ad8841102a2724201928d126606bc58b437f95ba28a420189c286df05ec5b78ef913090ca62a4859284931a0c34086b5147a2c7c49a82490c3213d40d343158dd20ca2156c61922a1045e2b182ad062a158c156811700563034577896f174206bc19789bd10b90c562e489ee855b0ab42e085c900560c52156c11700560dbc135c26b05590dee5ea832f13450dbe30b8cd704c5045e2e3802b06de045c3658ba115de27bc61183530d6a0a5c6a588c519ea078c60c86331d590dbe1b7802b022e00c43768625197e2bbc6018bef0d6a1b3c42087e906030e24180436f8056045c4a58b870ff62bbc4b7865d09de300a08bc02b022e17042e4831586de00c208bc1170c2e0e1c2ba8717108e1b3c21d8e8c822f00ac01886ed0e1e187c1bd88d7197e139c30b8263022e0c5436741178d6a045a18ac841102a15d41c6831486f700ac018861f0dda32fc0158967126e0dea0dec1bd0f550c6635487c70f920c642f8437b8c2e098a1bbc10505dd0dbe2d88a2303ea21b2074c6a901d21a0c34085ea864b0524192434587120d121b6c5b71c1d0dae40e849286d313bc3b74367820a2b121abc4c111990d4e30b86111845098e5c38262869b07f409b8bc0868b130c3be431789ee130c1c28316839f0d1453d411f823e073a1a4c72b13ed0c5e354831710821b343408dd2862f1fa418b4347898a0d1a084c505021206221a3c4bd18cd0d1630d861315750cf6644801b18a90cc637589d48657006c4c743298dd624fa18ec17b075a191a18cc68108650c5e2fa85f0861f2d945d88c4d13f6067457e41b597622a244be880318890216042879f03690c1e4b7861b12410c06261801a85f70bec50b894884c7098c8a842fb86520cac49041a38c3e068a17cc5b103ea005a178c90909de281a138c0110306062401e827085b30b644f142ef899627a2176c32f0f410ba62ac85ae85b32ae45ed8ab905b10b961c283ad1de9020e01e808285c7380c07e830d05820dbc1b5913d056f00f415b42dd864e44d2124c24906522dc216cc28f14cd0b5e10d9042857f0cd46fe41b5836a19da15cc3ad20450ad62c78dfa829f00440a7403f831200fc0c1426984d2256c1958b40837303740dc42b380721e920fdcec91e2a07ea134c32f064e251a05dc0bb0d6223e205dc6a910ae1b344b882691082210c05d40f7872603da03fc07f01820aa211fc7fb047d098e34181a680d701ac27c8262807f00fc13842ad96860cac4ae42ab8c8e1284146844e85531e7c176423f982a186c55642018402299c100823e854f36a4150c3c7159d0a765a182b915bd0a3688c84ef177e2b3419a8b1284a309bc12841678042059a140c39919c109ee2938389037d098688c817b04c2191a139c87d07860edc84242718312020c04a816084df0ca41968b4084bb0294434425194a20c9c53342258b12161c80a41ff83fe0894653424d96fa2f2c19a8b1e82cf157c0b34245801603ea120cc31166108fe197891e80ab01541e683c3076e429211cc6e91625015602a83c507724282118ce8107764242112c6110c2e3082111c293098606fa103c4d508f61c0c36f420186620cb44ad41ff8c26184460941f98dda1ea20e5ce7d07764232088c797046204420d3c6ab225d059e30f8e9307e9044635181110f2d050634c86a50356069a088c3e50ffd04063758b80815b36f4367402b815a00ac080800b179104060568239044103ae04c80950b5902b6075849b015903ae05687c1061a040432881dd005644fc08080ad004603f466785e301d50406056830d005604040a0800f0bb604420a0c02b227e02b418681010f3a007c0a0836706de1c0c07e8f94828302b418681010f3a005400f814105f203f409c82b722890506056830d020200ac0a082cd253215f42f08b21027209cc70f9144828303f40564101820202b4186802b01fa0dbc3818739030504060568e0302023814056830d0e220b243cb803d03961c443b28db306d5040605681011c05044635f8d7e82030b2450c82bf03c200f416080ad03fa178c89e8c5a815b0c3401581010a2a050408880ad061a0504080802b0a2a059a056c30d028200ac0808515015a04460ee8651022102b618681410d261a740808713005602b40fc836b137246720a0c14102020c3401584cf1e9d0506080830d0a8a07fc15682a702021c4c186802b06d6133c0a086f9100d07fe080830d0a8a0c3401581010a2a07fc0ee85e30e2643841288cbd01d507fe080830d0a8a3cec2ad8101861a06ec08041678dda08dc18c86fb015a0b8c16b831702ce07fc100857f054200244d3891f043a251a100c2e305ae059c37f86fd067a10541fe896e83ff1a7c65182cc828f)) (q (ReplayFast.packedGroup 6 0x3662ed84cc80ff036447a403d8c5215fc2ea8e35007a01fa0b5cbdf193a06bc4d64151855608c20a5c1b1017a0d82065c5d500ea0012062c6b1018a1652064c205005902fe00f801d0f95022e064816b02a1010e2ec836e8067070404d8032805b401c021808b005a109203ac1ad074501b634c82f680b3189c2ed88b100b21c24218826b1179010e1d89004805b00b480583b7200d00e60b687f500e900b6054808b200e030c05f804f08360ec41dc90011da23ef4802900f00be010c905802d2022097c0a5402d81864004027841b1f7a02fc768805f00861cf413390030e8e18ec3af920b007202a4036802d201a032c804837307be17941b18f910a563602065c0c320023ef405f8ed100be099c80180a91aee032c7fd825902974ac40c7812d1eb500b67de81930059032e2fd827707de16643cf406d87e20fdc80483750295010e01c806d07ee40241ba804280db01b40998f20805b00e405f8ed100be3ef406190010836013c054802d20120dd4099812d1e423d6c0b680c700861d0439e8743236e099c30181f70196400c0d982cf0c0a4032021c57f008500b605f8ed107ee3ef4099812d1e423d6c0b6802d00da031c8bf4043873e010c1f8806d1e410dee35586110bd90dbe3848d7286db361c201435f8d8233421a6c6530ad90d1e35e86da800b000c00291bd03750d064268160866f14140858b508663367c7e3404180822732192c43b14f50b062bf839a855b00ac15e834b0526072e0e583cf0559095e2cf882483170b040c5415189be054200ac015061a095c187800284af005400f80210f4a095a187c02b06950c363c490ff0132459c0a342f986e20062169c4d105a5081e0828237040d0bde38590d685e318546ff42e9813e3432172c6bd0bb90b8e1888514854f0c445aa426b8d7a09aa136c5d9016908de352914a837304fc0dc8359054d08ae313870f0ce210bc2fc87750965072631387090bb643b20e3c04f00ca10848f741a3865a335207fc0ff0936045201fc5051cc6072422a803e822f19a4333411582ee00c207fc11501fe1b1432281a30ab21bb48ab80791b9504562b1814f1e4619144e681cd0a0a042c63b82e91bce1a5c08b847e80f70024131404184da003c0ca803d04da08dc03d800f032a010408a85df1c0a1564791802b07ce0bf46f3887e80f708dc30f81c700f606520e3c26d001d04560e3870304da003c08a8194838f071c1158d17046e192430f867284db0b8c0158709038e09b411582370c9216d2171c0971a290b4e35f86e083ab451c0ea90c885870b0c14b828f14ad0b0e543828b17590b062428486855b0edc73c42ab87a20ee473c429985320f9a0fcc4ff03f10a7631690de852b22541dd849e851b0a3421c843b15490a366248a76823f455402081d9023e1102135c5d70db9093e761824e84731ab413584b5130608e4549426b896a2fd212acbb117aa2ee44ae8d0305ca2e82127c9ed13f2280c4df82498892382211cc28b0ab905560aa915483f707ec1d8849e823f1a8434d85550d8e0b0c08f8284845f0f1c851421590a60bf429441c5838a0d020fecde304a905563608709116e1b7c09482bd02a906f6612838d18ad06d61c38e1682eb302c0ba8c98834f33ec658416582ca123a084c6ed093901e603c810881ff1bb48b78f2280e7141407f8072814302840518658829f004c0a7817700622b1c1f2807d0a0e075c0838188833307d413f414f82ee00c40cc86230026141c376856321ea03f4008807b032a053c4f0866903121e2420281fc80f7141c03d87788333004c3918013034e066429f85070ac603f40c181a505a506660d385c70ac61b2c2f184d300260d347108198834f05dc01886230dda004c3658c9e82ef05dc0d3801301fa0b8c70187031bce0b040c1824f22f642b20d3c563002605dc07e830d05c6207c381811482ef004c2b180fd061a3884667881e822f1efc7888834811b18640d340138ac6004c691802b04d6004c3558cf3011a05dc35a86cf1082212c3dd875b036a184408b85f0836b2e2c1de841e82ef00ac1358013165a24d4589861109de098a046c01300562b7c35a808c822f0bc41469274811b2f744f2895d177e18442778d4c8027004c365802b0062158c17c8df68027045c01580310dda0fc40098235217a06d43228f23139a027c1ea821b04d606f410a84c50da621040bb87bb0fd21ee48218b750602431c5b2836f05ee023210ac6cb163e2df48218347206e3b820dec26b13ca25745df8bcb16860a7419290d2836b00ac6de86cf108220540da86f5198a0dea0dac6cb005600c43768117002642f46de86cf10961d6c423871d10821fa411a83f10ac6177c0de8177036a191c4d19149192506d608b802b0062212c3ad883f0f6621043dd86ed217a08d432d85e5042a08bc1ae835f017206bc0da8948845f212c3ad88470e3a446419a81af13aa0d8446d836c842b0934505847716f905de55f884b0eb621243a688410ec22c7c58989c9113e24d456884c5035e41540a485391b460d840bb850f0a220cdc14a8850837b2f544f28adf177e1ae41808bb9206e0c3a0dac31f1d6211dc0de4013805600c408b81b5139a07340098215126e086c1248abf0d9e21043dd822f063e294c30c8d38845f08e45fc8a3c842b00ac49b802b17762efc53482490dd2) (ReplayFast.packedGroup 6 0x10e44ca4159820a451c0e084511aaa132c0ac91210cfe177c0f7415983aa0bba010c0210c4a1584114815882bb459c0c6834b199a43243c381fc82b3105c896841282ab40fc83183591fad054e2a485b7011904de09b8996804f009c3f640518bc6177c3228050827f060c29e853e826f14344c7413580563afa098c14905b9049e4938439125d047e7c6907d024e3d4a06dcccb05ca0bda06cc6ab0f59035e0b28b0e819f002436740cd8b6e0a2c1b640cb89861f32060c8ed023d02ee167814e817313ac23440b78c9e20da059c6eb057d02c6261845881571aac1b540a789d605ba00ac6ed002a0fb2050c199002d027624d814e81230c140aa40878c8a15643f940818baa07d202cc6cf1082211c3b3872d00931dc431a8dec807b3d4c82e90251d423c2484c8ff702da0242019ce31053900be1888206804f0e240f5400d8bae0d1a002c03d006600142d88059005e0204006898b004e35f40ee80491d4630740794049806600142ea802f005607640bf8030804f00ac0ee8958801b02743738081000a00f401780590baa16c4019802b03ba24dc00686f301750036019802f005600c400680d7007a00bc01581dd0dce001404085b10baa027449b80490d52009c10886d3010e21046da83ad2052183c536409d801a12c429f4087805e1b9c00285d50b6200f48a8860d18310206002804d8bb6003a024c059000a176c007897d000a176c007803d005e01642ea85b100921d1442489a3224e3672024c049070a25ba024d127065500be00285db004e17540068131034d009e026802f0092001401e857f001a189c387865b1b2208bc04088110cee02dc12b83c7213e413480d8fe700ca082c12d8193004e45cc77a82351169020601780050afe1754019866b045a34b404081e7078e406a040c0050afe00bc150800d045e064c002802f0afe0a84017803d056e02ac024804d006608b479880050cd6106439f87770a5602cc1aa802f009214ac026803d056e0034002866b083202ac29f870f1b2215fc04081dd10a6064409a815d0455013601e80330c4e1c3c26e83eb014a02640158dae805f001401e857f0baa020400680330c4e1c3c71e8e951d0a064c04384dd07d619ac11682b71a5a029404c8e991cae37cc726802b055e099401783fd009a08d40b84087810238f40068e950326001401e857f1d0a1754019865b0a563a440d88065010e19ac11682b71a5a3a6472b8df3153639340588265019d021e006808103623a44002857f1d0a3a5471e86270e1e196c2958e61017219dc1f98257088a39343f1804d04b6190202cc00d09fa1e9a01cc491007100160ee809d000a0164269803d0c4e1a4c34c89c519be00cc38781370f3e00ac3f2867a80b30274269803d09ae00cc2678627000a1a542c1802b00622fb42d18c83070212c400781dd040229e402c4005800a463c04e84d3007a189c0508583225600146ea8b7300062062002c627014200f404e84d316e627142678081000a000c35382c9027200f4313858322561c3c0ee82bd0cf6202409140058c4e02842c1803d013a134c619839d16e6271426784d7010207740078087000a1a9c88380da81431a6c01586270aa200cc38781dd0cf61c1c4fe87c4813b003429f40859a6a06cc4d3898d12da0f6484a40818102189c38781ad0cf5020601986270baa08840d682a880b322e462b400d83ba00cc015800d0c4e1c3c10a80590baa020405086768103167433b4059801a00ac10a81c4801b00ac02c8033007a3804040800d013a27f428e851b0c4e1c3c45e80d9001e02140b381ad07ae38042bf857702b233c41498c251a42422a04ec03d0c4e00cc700800d0552088428d803d00663804006870f0c4e19dc06c88bd0a3a15dc2bf8e010f6e02740ac8031052604fa006c6c31a1215442ea851d007a189c38787510cf6030406580a71aaa370400640a7808a15444e28dd5058a0be2040c51b0a3a00cc313870f054a02040a982a88103036428d851d054a003c01e86270e1e029c04082790ced0166319805902d21c3c3138671019a14ec6b140cd835a03320b4c03d00663804313870f000606ac015887282cf00f40198e0102ce0adc0d6800482cf0774019802b05fa00c442981370aee05662208528826f1c3c313867080b31c3c31986270ced00f687e803d0622016201ec00f21fa13fc01986270e1e0f840ee9205007a19ea067c04d0a2d01fe1a5817b02a100ce38781f903be07740dc80cf03ee43fc38785db001e154c37680330b6223d403f887f03f615fc01581d9034214fc3d384b1026e04cc27387cb22aa059c49b8159062a0c1c0b441fb819e06e40fb90ff0e1e35ac2bf85db001e00ac10088970aa61bb4019807f10fe15e48ad824f18ae05644ad898312da247c11c824882b3056400f83e682b302540ac81a103f604cc29f41b98e1e033c86d81f700fe13f428088f50afe077445a802b04aa0644181834b037108ae14a8bf70f7907de06781c58c4e1c920d9c1b307a60efc84841b385fe3a020d8ce9508463a42067c0cf0cd6345c16f40cf819e154c31385831c2215ca067c5530c4e345c209407f83ba15e41ea86270e1e01fc2a981c50dda110446188b501b200ac115857f1976133c5ff853f02ba142c0d882231e9a06fc88c86470496033c1b281ed162506c6015834b04e5))) (q (q (ReplayFast.packedGroup 6 0x67c144864300f6146201bc45d120a00dc0208c8b0012053a01bc0371916010622e806b0a5a239201bc00108ba239427388d30d9e210440a870f18ee16a4643400188ba0004645803700d6027448240379912000464585c10c2201046018037131e0cbc13140419912000464585c10c220e3402780e8806f000404e8c8a8003322450385c508ba012c6438001131e01ac19781728003322450385c50096321c2a582970082184422e806111ca1c2c5ba8037153a43841a68001103a1d5410c40619912281c2e2804b190e013c43a404b9912010437686230096263c588805f887e31e2027c32716e9012e6448a07052e184435584f916ea02cc5898cc91ade31e2020cc030876322201cd07700720edc83e40398006088420d804f1fba030c82280a9012e1e24778812d02663de479f818f007242040258041107a1ca41aa8359059e1cf4835873f0c5e097c841404b846a34546bc4039831e14c401c40418f1204cc7788d1108523cfa012cf5f025e4092001c003004a210402080cf0d6223ac35980090da6233c5c188bf098224e44704041911a0094420800311421ad42e986ce804b012c45187bb0082018420f8024809722fc3dc806100ca213c46a4041805622a2001c8f7000600ac030806500be010446a887b11522384277832f009622fc42788010e9e05e4072831100da452a025c8f7008223843858d6a8083000c43d802b00820cbc454404191ee00ac030806500be235445481af06d2112c22688bf119e00ee35f802e804b2e0c450400391ee00ac29680030936228c44d88a913420184450833506421eec3e3837d1119000e00180250096019402f8f031d9a14c447040258096000c02f8077014a028c217834f00c601f40128ceb01c21bb41f185fd0d4e010401d407780ee018e02f800300c6012c76d8eb319ee33e406588e11152228c46a8041064e13a403c81dd1c26239c1bd88f280ef012c001805f1a2601dc35f803b8d821af44758209019600ea03bc077110601f467580e1004a1bb4661407d8006018402f8eb71152228c19a88a1060a3ad203bcd1300062134376915700fa141c04f8077020e061a03bc09f22ae000c0ab88c100ed01f6025800300be024c3ba829900fa45dc02088cf0196341c7578efd1dee12344708065088622a445988a311aa0c9c1fd859a80fb012c001806100be3b044388eb900fa032e46788e10a1a235203ec06100be122c0a0812104f63ada025c00300c2017c889804b014606940d48bf7030a060475d851f224604cc1dd8de88097000c076911300ca017c6828bf702c233ac29e801d0d4e149402f806500c63b64052843108ea23ac41682031da5000e001843700fa012c384831b11ca0184032805f11aa22cc45f884f0ffa1c6407f83ff071a032a07fc617019707744734079a43a44ec030806500c6139445188a90d1e3b1a001c0030e12012e470807d116610f44794041a2ee1afc3e984af0532028c070400382fa0424001825280773b5478585911df9000e032805f00c610dc0018cf9004a3412001c4370fbe01f401d91d70466000c05283ea807710dc8bb806500c634ac6c98691085a365a012c8650681008603c84390ac61b2c0bb8115004a00ec009814f0096008439b85c700f2185c1c08b011a15009603c86170082004c01d814f01960e1c0128aa101fe0a32065c43900f301040a78a7b002600ec03c80130d9600ec0bb814f0ac6012c08a80210e6e046c26287bf1e2218943d2822707ea104c319821b02560ca45d080cb169e410c57540cb8076004c2828115021205dc36580ca82572e445a3904315c5008622a8453004201e4142411b82ee00ec2e3814f0ac61b2c0258b010d9e211c38e8bf115ce046c35c89ea823705dc00981150076053c36585050212301c065c0ff0e2900ee0a7803b181a00ec622838911ca185c029c5c7019500ee01d84c10b8e0d5c1c486d30d16210440a8570807700ec0a7805315c2046c5a2819d13cd046e262814f15c204545f3811b087e2faa08dc9cd05ae2d12029c5c70c2e13141c386d310822054744403b829e05dc01d805308722e3a029c14f02ee2e842e38052807705dc3658baf11ca053c5ca803b188a185c2e387cc80f7171c1a240418082027408d40418236053c0208619046a008c49b8abf00f5046e020811b0ac601040858505046a09c208dcb83002501060208177046a046c24d82fa808301047a5811b80120562020c2350026045408d80410255046e0bb811b029e056c1968bcb02ee2e842e080531761056e2e0815991ca1864131412b82ee239430c814f025623146fa82628257186419688c50ac62f0c5d48b990b66014a08dc17711ca186411a8a230b92053c131832d219e2f1c0298b9c8117162c83940858096075c19f404b820a132c02584a713d23c448a38b8302b2012c042815b0f7e046c04582b30285046e095834b052a44640e5408b93d23c448a3815b1706120c3bd815d22323e948338fd320d2419479a8ee90a5e108c04540858236129a025c9e91aaa448402581a91acd012e6aa912108a211ec4f484010e0a3c440ac91471706056c292924104ba012c2338d5707ea00c414985df04420212025cd55170649048a389e91e22056c228847b08021bfc38281590946012c1bc879b07ea00c40b2812b00620ab20b2c77b12da) (ReplayFast.packedGroup 6 0xac3658031010e01a407e8b230a4e0d2c667839b18961b2c2618c15070a422402882d7170101a60348b22810f16c4050407fa4a642f2034c2cf00262f44167801300d228540ce8b8080d30b3c009803100fe16c4043899f00d2348c2ac82cf139a19146a38c8f000206bc2048c69039a3a6a034c2cf0026267c4a1803100fe021c2d880691a460b3c4e686450436091c2938b811a860c7c86d87bb0efe323a034c2cf0026267c60a84fb128600c404386a9155a08fc034875902021802034c06903e6090c148821b139a32a2043c2cf0026328203fc6b5059e004c367884b0eb601fc4a1852706b901fe35a82cf00261b3c42087bb0062285465082971952273410d831f170101f616086cb096200241a5822304e501ee83182c10762418203cc1330f121dea03bc6ab0c32068a035c02b001200c2027c2f10c6a3712012c1dd001200ac0fa802480731ba427785f0805300e407d4025800a00ec0078009040a0094014804f0012174c5538ab1147a01dc490404f865a0032014c0290e06001402784c5097a130c4ff880d1889013e50d800900621fbc1c08553000a456442087e9141610e44f7805d1e9100960048205000a00244f28a6917aa2f2c56f85bd12f61ccc0f684c50572408c42382cb1e4a0eac3c980250426031c7e08283009d00a600280090c4e3f8c03a86710c6601ac6de807913ca2f545e58adf0b7a25ec39981ed098a0ae4811883f059603147298f25074e1ecc012868d0a9e00a4063805480f300240358dbd000a00ec0078627126e01e45058909098a06bc456875c80f300ec007893700d600243138fe3000a00345588a3d12422a9c2df807783da06bc7e0400d9b7a0a2c03c897b00ee212c49a800d163d01e664989a3098a220203bc63d252625ea035c62700123f8c01d800f000a32c40b58a25165e07b42df8fc08077024414f803b116210c40e4803b805602442ed806b03ba1c240db829f035a214c6788005007501be0c58c6b00cb0194256403b80fe054412684a11b9e143401d406d826e2612035c5db0c4e1c2433d4067801202b2032c2250721018e00481150c3e1bb400488c3002501860e7861b0c2a308a02fc7c3028d000e0018e2480ab000c16d40538006469a027c003079501168c289031c5229a2004c3030012064400482bd00560884005804f008a45540928133117601542ef80050bc1013e15e87c306bd0116110800b1792148415e8009059a04940998105047a0342004c0090606014c08682bd008a45f40dd8d8f01ca041409487d90d821b142ef827f00c100260298303057a0224029811d0606043415e81bb00be0b841c9879b0d820bcc01682cd01ca04a40cb80610012013c6588c270115018683b8e73077e047a02fc2bd0d8a1e6c170405380560c0c02986c10d8a017c3e18221032e03ea02fc30305ea014c36286c1032e0912027c009009e32c2029d18106060af401587c3044204e40dd8105103603d43cd8660809f16e42df827f000a288a00cc0190aa20782025cc57193a26b40538b8c808302546759262806f076c0eb87ca805f39041774027805e041463f400d835e1d8a000c02718fa00040158bbf006e30ec0068b83162500360138c7d140e000464585d3001a1b4c4208815059e1ad405d80210026300c35d8e651876019c54e40278002322c01386b5059e281c2e9800d0da6211c3c9802b03ba2efc0188a9d0c7a016464080811911009e0138c811626281c0008c8b0ba60034369884b0eb620fc3f888470f2621043b3802b03ba2efc54e828b1f5a084c19981e317920c0c24d8c5d05ea263c1d6810d03e60a6c601819b1875009e58980270baa00ac6448b13140e000464585d3001a1b4c4238793177e0a5c0ee83030afe0ac481e8218804f0c0c0008c8b00562efc50385d3001a36ec83e81dd057a077c06081d9153a337c2c7828b09b2411400282b08003000435e826d0082135c013404180021af4020831105ed010600083db004f017c64440018082009c2ee800100962c4a000cc7d06122efc00082a71875009e0208c7d1902281c384804b1626332418581d111ca317461d80270f01012e5038c8103da0b3c025403b940e010463e8c810806204c372804f16261ae401d8c5c809f010463e8619140e32042df8cc90616074462e8c3b11ca03e2020cc81140e010464487090c4e176c0a681b71fc62c4c15c8c5c8083281c640843f18f23324027400d801a322c26184c5097a30ec63c841118b9003650384b100562efc0208b13001a31f40008c3b007631740298c8907b6320435c81ed1042033440a8a9d0ff2300c188836680a7003463e803b18ba12e463c865b0622036a01dc02b177e000401d8c3a801b003461d84bf096a31e41718c5c801b281c258802b177e0104589803b18ba12e463c870b000a01bc0068c89131e320414b832f0fd62dd2020ccc918f212fc25c8c3b0792317201bc0370081000601b80010083322c0208c030c2e0e3402940018002281c01b83890b96018403187ed0e2e1d4c2b88c870a92021c64040638f02134462e40618e120f6c8a98c81009f2c4c0f6804b86220322020c037000223440a78009013a263c1978a07008231e483a870f09fe1b3c67988411f26390c3058a9d0212321a020c003065e13040d786d31b462124425874d0eb614e40a58361083a)) (q (ReplayFast.packedGroup 6 0xc8c04fc00900cd007600e803e813b00ac048409380920154176803e8007000c655400d80060032025c00300950246001816a811f000c658408b800606f2044c00304d1021e00182008103000c0ba407d800607fa03dc00304a101be001826e80db000c8ad406b80060b62034c0032239019e001829280c7000c1d4406180060fa202fc003190501760018b9e80b3000c61040578006289202ac00317bd014e0018cb880a3000c612404f80062e32026c00318e501260018c9c808f000c59740458006315a01fc003135900f600189ec8073000c5014033800627e2018c00318a500a60018cb6804b000c55e40218132017a00ec4ef0001006e01c80008033007450940138216398c5a4803e801b2f7c4d6832f144a1aac000915b09de003427f90db1972184406c8dfd1062199431982e9052500364d6800117be05ac5c6814905ba002459740038012000a003c34b00de05ec12686470a1a36e2001c007002601ac2a986ed0d96000c006810f0afe006404080050f1a077c0ec858f0056041423e804705de1b2428f86a7058e037c0c8913700f2049c096806d01c5006600980070006003403581dd0056006c00c8a69010e1b3c423872d10821d9c0ee857f0f1a279449b804e8033004c015806b000e000c006801b0afe006402c843f0d6a040c65d8b1e8033004c0158007001a006c0ee89c103ba0ac414b80190eaa212c7cd8a3c803707741588e8d14461b3c4238793008a00662bf80dd043100360038003002607640ef806b0dda077401586cb0fde0094140804d0d9e211c42587930eb6003400c8bdd0aa6077c0ec86ed0fde188401582b101ee017455d828b06fa0864109833300ae078c15a87150e0e141423883cf116a00f200cc013005601ac0038003004a154c02e87ef050200340ee86ed03be076402686cf01ee006402c82b505190066423872d10821d9c534855300ba013c21d8240801b07740ef81d913ca1bb40268052800f01ac00985b10ba617340128a22800700340148013000600342bf8019000e1e240c840198a0206443c4899c80070034014801303be15fc0ee8019116a001c01580030562006c006819121fe0d440aa807b0042040c36788410fd20ec40df911903a605ea010c02b099e01f46b040078026077401580030562006400d800d03be01ac3658dc7011e00a4087857f0bc200b42c2819121fe0d440aa807b1d9e1364096848308360ec40038f708007008400d801300d6020403388410fd20014365800f0cb600046ef80028043006c009806b01020014365800f00c5006600d800d002607640ef806b0dda07743658111009a1b3c42087e90032003c04080050062018a00cc01303ba01ac37681df03b2044402686cf10821fa4006802b0562008400c904505860d2200cc6cb00260774035800d03be044401586ed03b215fc2f080190f960f940198dc70091006e006802b010e2ec426186cd10821fa4018801a80930ac426c8045208100c6009802183ba01ac0ef811109860a8c000401b8056021c0098bb109861b34423872d10821fa43b3801b000a014200dc06b03ba00ac00d89d714aa2e74120804e8037377c000400d8026077403586ed03be0764163804d00560084006804500361b3c4208847107e212c3b387e90f261cb43f8875b006224dc1ae80530432084c030804918aa2cb4261863d05aa32bc00c8c7100aa0cf2030ca89147a24840f682d51562006454a846f00ab0ed414d4053944601644e0403183ba1bb40ef81d9058e013436788410f760b2c2838183028a00c4596841f171501366de8019020500c60a28059147a107c529401ba24a27945348bdd1082211c3b3872d1342013a006c3f1002601ac01586cb0cb6003c04080051b7a371c3678841108e20fc42480010fd21ee43c9871d0f661d3400189e515be2ec44ae8bd51796006c6a480e703da035c1c58383042e0ed42cb868d0a9e0152001c8e51b8e00ac00981dd126e1ba40798dbd0d9e212c3ad88410fd201ac2f2856300c6006c6a4838b0706000c00689091416286c44489c901ce1b440a581af06720cec21a875d00a608ec15d854f03e2070a001cdbd0d9e212c3ad88490e9a211c3c98a3d11322ac44e08921154e150485f86d1029614e414480028043004c0ee802b004200c4030804d0baa0014183806710961d6c02880690c3610e455340318042004c0ee802b006201342ea8005126e335c18c805100c60c5c4b78069981a27bc4018a7a80c700ac00981dd126e27ec0068a8880a32e8421c8bca8063008400981d903be01ac37681dd00561b2c2f08019020600c45d0843b17b900c636788410fd201440188c5480a3016419240319576308c19680b08043004c0ef806b0c42154c37681dd00561fbc0128b73101e0ac403080450af61abc6d5863319ea31545ee8abb165a03542618cfe80271b2c01880130b8e008403480630bc6053c1a98051073606d407e882f1fda3a2415b8717209e211c1ad86cf01d21ad450240878d6a2b7a034c0310b8e00ac00080511762130c18087451092340456f40518062004c08580310042004c28084d3027e440a018c051005600c43658087011201a4282810b228e040c36788410f762c8c58e8182811300ac5e8405180562f4401580310d96021c59180510a4e1ad4367884b0eb62ab41be8a1480a3) (q (ReplayFast.packedGroup 6 0x44ec00786470d7a00140dd839b0fb218c41b880132232037c00084b9001a001e06b80068027000c07e90f50dae050a008c003001a093401781bf097e004426883bb20e50046001802f037e003412684bf000a1344737400f8006161400785dd0e1234ec00185271e9a0034013817b049a12e42a485cb11ca06fc1c4844908c645743f6400f80063d3429385cb05a60c7483b400d8006003c006802b0a2a05ec01384d705ee06fc35e84b5063a41ca007c0030056003426b8005069639a483383bf20c50036664800280170a3c84b40078a3e00ac00481bf223205ec12684bf1a9214347d587e90292202c29c8b42800b00143c4800701fa08840208180800f088400180070a2a1344005800d024a03aa006c00309a21afc11b84a48017000c04a8515223d001e04c80950a52000c0038095004e1e2429f800b024a034c006800900560d2c13a81bf223212fc1a185311fb10036004802b069609340c58d3112fd002e003805b012a002409e80bf0245001e0018789005600840548095012e001c36a813309ae14841668133001204b43c4802b06961a944138675001634d400680e30626109c484802d1f4a3f4c7b781e9081d00360048934801700ac00480792231001e0018789001200ac66582d3000e003c34c80b50dc204b40058221012e025404c8521104e1a641ee87d10019003e8a58002801b0d2c130800100ca34d403a80e31265001e00182d3199600ac0048125006a04cc87f86e32216148432b8205000e0002002c3110007000c007800500c2000c0cd800c801f0034001819b00a210ec0294003801a00bc00180130001000e00780150005003e00780108007000c00d80170bc6424200ac00d0e1e35aa009c0490a3e006c001800f211e0046004834a8007000c0128015001a0cdc007801b00120d2c00889511e22020400c83b900250066018831b066e01cc212810b03ae261c731850502c6117408b866f077639747348e070f0602f4107812f106a030470d8e7b031e031c0e3875701dd004e006833700e610941dd8e808023005400681d7130e440a001c00d005e000c04783ad0099000e0068015021608d414385050012004c00880030d2e1a7435081e50bc6045c31485af1a6602ba001c003046a0034282800f10be1cdc1078e63032a03c41c08b0d10b21ffc0a280290c7e204c90e806e80270034143810b0a0a004c42c818901060254038801902c100560118051004600cc00e800f00da000c3558085001a006c004834b002a2c9c049401d804600e4007808900fa0074006803d1706019a01ec00f00da000c355806921f100e600780548067008c01f802500a2003c02a80030d5633cc2ae828b00ad008e00e800f0046021c00d8033004a003c001805500a60a441ae83b10eb602aa019c023004a008c019802919e6000c2a5800f010e007402b85cb011900ce0078087001a0074001802f007a0094019808f075a100c01c403380061864355800d005e3c8c01983d5000201242cd844d009900f63b68cf3001e021c00e80030d562f340124033801a140c007802f0c8a02dc03f88530a521e9a011c023009d00c600482d103b60c32011c01b0012011c01f800f0112000c355805d003a02840a480008037027c007c023001b00ac0078053008a006c01f8055065e00340368cfd0f8e0024033927500ad006e24d804f00aa011c00d804b11ca0c9c033800f01fa45c40a2841f0f761f1c1ae803d09ee00c4052803280970d2c033800f0166003402580fd001a01640ee82ea80b30c9c5f180a080370d2c033800f001a006c391804b80d60ac4198401b815a0112007c04f0036126c00d8001001e07741758003011201b4006801d0bfe1d14022803f0896052469e8059009602e488483d50702022c2588d1c8037000400781dd05d60034033801b003a022402380a7007d006e00781dd05d6006c02a88e5001a02c403683270bda487407e8183028a107c023401b8696026c3918014801f015403b807b001e13fc002870f05d6009402b828b008a01b40068c77015a018a007c025001e017c02a807b11ca003402280570d5a17c40d187c7251a02ec048400f91ca015403d800d004a011402b86ad0516003c4e6800104361ba4872400f80ae0094472805500f6023c007800300da054a007c0450d5a0094006800f013a00fc00d87c6813b003c02b809d251902b6275800080ef01dc02b8025007e014402286ad00aa0a2c036855c80ef015c0288025008a13dc007800300aa01b405d807680c7018c872400d8186003402880858c2e0774001400d810a030c08980ad0006182c01487230019030e05680030c320092056c085000a02b401580090002015401f8091008e04c402740ad83ba003c056408580a6184400181dd0cb602b203ac2e718d500be013802f00ea00ac042402f80ea40dc082802e818338e41dd8fe080eb04140138d5511e2020403a857f06ed01d62658105134a1c0c03a813b020a046410f40598d5a0162059c0b10182185c05980028183141c02840bb8936019a058c50700a202c428080010a0a0114770838511dd02ce30d81dd004902c6027832700a90176305800d005101662758860807b016402e8297007902b6012861500a5029e0a480a080930124286804c814b0c9c1d740a3807604d2050c6eb093101be027806f043a) (ReplayFast.packedGroup 3 0xc1888009061e00040028e690776418a000c02b0012000c7a68001000a001c35e80a30bae1544106827d0b49001e001800100763afc7a68001000a001c0058205005a082c2bf903c80170814106400780020774001800100763d3415884a10016396a000c003004e000c7a685270b9606fc1c4801102f6003412684b911ca37243f68717112612843f4880b0fce44ec00281bb002641c483786d7000e18c487a80012231001e001800f0c8e010c006824d087210fc61140018972003401b8001003e057c003401380063d3429385cb037e0e24008817b001a093425c88e51b921fb438b88930942076c3f4880b0fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33720 : (runProg 6 (evenMask 217) (s33720,get4 s33720 0) p33720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h40 h63 h64 h69 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s33720 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R Z7578 u28 28),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5161 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R Z5730 u109 109),Z1955,Z1955⟩,⟨Z2767,Z6735,Z2767,Z2767⟩⟩,⟨⟨(R Z295 u69 69),(R Z4162 u84 84),(R Z7766 u28 28),(R Z295 u69 69)⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨(R Z2188 u122 122),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2938 57),Z6854,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4911 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 Z1421 90),Z5474,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2390 126),Z6068,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3201 126),(R Z7021 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5023,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨(R u82 Z2605 82),Z6436,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3479,Z7262,Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R Z7615 u99 99),(R u65 Z33 65)⟩,⟨Z1044,(R Z5190 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z6760,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4367 u63 63) u127 127),(R Z7799 u99 99),(R u71 Z330 71)⟩,⟨Z1207,Z5293,Z1207,Z1207⟩,⟨Z2222,(R (R Z5856 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,(R (R Z4936 u63 63) u127 127),Z538,Z538⟩,⟨Z1470,Z5495,Z1470,Z1470⟩,⟨(R Z2449 u109 109),Z6160,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3323,(R Z7097 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),Z5047,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R (R Z5607 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,Z6500,Z2652,Z2652⟩,⟨Z3528,(R Z7336 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3859,(R Z7693 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1100,(R Z5224 u93 93),Z1100,Z1100⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5771,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R Z2849 u63 63),(R Z6790 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4594,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5420 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2254,Z5960,Z2254,Z2254⟩,⟨(R u121 Z3048 121),Z6929,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4972 u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1578 u63 63),(R Z5519 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2503 u80 80),(R Z6236 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3375,(R Z7138 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1828 36),Z5632,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2677,Z6580,Z2677,Z2677⟩,⟨Z3610,(R Z7421 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3923,(R Z7733 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2147,Z5798,Z2147,Z2147⟩,⟨(R u40 Z2894 40),(R Z6832 u99 99),(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4671 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2316,Z6016,Z2316,Z2316⟩,⟨(R Z3121 u122 122),Z6983,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5003,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5547 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2551 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5124 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1898,(R Z5709 u109 109),Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u100 100),Z6672,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3677,(R (R Z7454 u80 80) u99 99),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨Z969,(R Z5174 u84 84),Z969,Z969⟩,⟨Z1969,Z5734,Z1969,Z1969⟩,⟨(R u62 Z2774 62),Z6740,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4185 u63 63) u84 84) u127 127),Z7774,(R u7 Z304 7)⟩,⟨Z1187,(R (R Z5276 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2198,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2198,Z2198⟩,⟨(R u57 Z2943 57),Z6859,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z484,(R (R (R Z4920 u63 63) u84 84) u127 127),Z484,Z484⟩,⟨Z1427,(R Z5481 u109 109),Z1427,Z1427⟩,⟨(R Z2396 u109 109),Z6092,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 Z3301 126),Z7032,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5030 u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1726 36),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2620,Z6452,Z2620,Z2620⟩,⟨Z3503,(R Z7276 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,Z7631,(R u1 Z37 1)⟩,⟨Z1056,Z5209,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6766,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,(R (R Z4467 u63 63) u127 127),Z7813,Z334⟩,⟨Z1223,Z5299,Z1223,Z1223⟩,⟨Z2238,(R (R Z5861 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6892,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),Z4956,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1509 62),Z5503,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6184,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3328,(R Z7111 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5053 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1770 36),Z5612,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2662 u99 99),Z6524,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3545,(R Z7358 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z7701,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5228 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z6809,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z392 1),Z4610,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5424 u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2271,Z5980,Z2271,Z2271⟩,⟨(R Z3069 u127 127),(R Z6938 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z609,(R (R (R Z4978 u63 63) u93 93) u127 127),Z609,Z609⟩,⟨(R Z1600 u93 93),(R (R Z5534 u93 93) u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3382,(R Z7152 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u36 Z1833 36),Z5636,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,⟨Z3616,(R Z7433 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3947,(R Z7738 u28 28),Z267⟩,⟨(R u7 Z1148 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,(R (R Z5806 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2909,(R Z6839 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z458,Z4698,Z458,Z458⟩,⟨Z1378,Z5458,Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z6024,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z656,Z5007,Z656,Z656⟩,⟨(R Z1654 u94 94),(R Z5552 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2566,(R Z6328 u80 80),Z2566,Z2566⟩,⟨Z3443,(R Z7241 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z922,(R (R Z5140 u84 84) u109 109),Z922,Z922⟩,⟨(R Z1920 u69 69),Z5713,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2726,Z6715,Z2726,Z2726⟩,⟨Z3708,(R Z7464 u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨Z989,(R Z5180 u84 84),Z989,Z989⟩,⟨(R Z1974 u104 104),Z5740,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2783 62),Z6745,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4195,(R Z7780 u99 99),(R u7 Z317 7)⟩,⟨Z1197,Z5282,Z1197,Z1197⟩,⟨Z2207,Z5843,Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R Z6863 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4926,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5485 u109 109),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2405,(R Z6112 u80 80),Z2405,Z2405⟩,⟨(R u126 Z3305 126),(R Z7058 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z713 7),Z5036,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,Z5599,Z1744,Z1744⟩,⟨Z2632,(R Z6468 u99 99),Z2632,Z2632⟩,⟨Z3509,(R (R Z7297 u28 28) u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z7639,(R u1 Z44 1)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5214 u109 109),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z5760 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2818 126),Z6777,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4534,(R Z7828 u99 99),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1230 u84 84),(R (R Z5306 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4960,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1520 62),(R Z5510 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u40 Z2463 40),Z6200,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3339,Z7124,Z3339,Z3339⟩⟩,⟨⟨Z778,(R (R Z5059 u84 84) u93 93),Z778,Z778⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5616 u63 63) u127 127),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2666,(R Z6536 u28 28),Z2666,Z2666⟩,⟨Z3550,Z7376,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,Z7711,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5233 u93 93),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2112 121),(R (R Z5785 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2872 u127 127),Z6815,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1352,Z1352⟩,⟨(R u76 Z2278 76),Z5996,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,(R Z4983 u109 109),Z621,Z621⟩,⟨(R Z1604 u127 127),(R Z5538 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3388,(R Z7157 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5642 u63 63) u127 127),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u36 Z2685 36),Z6628,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3645,(R Z7443 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z284,Z4082,(R Z7746 u28 28),Z284⟩,⟨(R u71 Z1163 71),Z5262,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,(R (R Z5815 u63 63) u127 127),Z2173,Z2173⟩,⟨(R Z2925 u104 104),(R Z6845 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4726 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1386,Z5464,Z1386,Z1386⟩,⟨(R u62 Z2360 62),Z6040,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3182 62),(R Z6999 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z665,(R Z5013 u109 109),Z665,Z665⟩,⟨Z1659,(R (R Z5559 u93 93) u109 109),Z1659,Z1659⟩,⟨(R Z2584 u18 18),(R Z6348 u80 80),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3452,(R Z7249 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z932,(R Z5148 u84 84),Z932,Z932⟩,⟨Z1924,Z5718,Z1924,Z1924⟩,⟨Z2738,Z6723,Z2738,Z2738⟩,⟨Z3716,(R (R Z7472 u80 80) u99 99),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,Z7604,(R u65 Z26 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5185 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5746 u63 63) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2790 62),(R Z6754 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4249 u63 63) u127 127),Z7792,(R u71 Z322 71)⟩,⟨Z1201,(R Z5288 u109 109),Z1201,Z1201⟩,⟨Z2212,Z5850,Z2212,Z2212⟩,⟨(R u121 Z2957 121),(R Z6868 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4931,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1459,Z5490,Z1459,Z1459⟩,⟨(R Z2427 u63 63),(R Z6132 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3319,(R (R Z7072 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5603,Z1758,Z1758⟩,⟨Z2640,Z6488,Z2640,Z2640⟩,⟨Z3521,(R Z7303 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R Z7672 u99 99),(R u65 Z65 65)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5766 u109 109),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2829,(R Z6784 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),Z4570,Z7849,(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5310,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2247 36),(R (R Z5872 u63 63) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z3033 57),Z6924,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4968 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1558,(R Z5514 u93 93),Z1558,Z1558⟩,⟨(R Z2477 u64 64),Z6220,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3355,(R (R Z7130 u28 28) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z783 u12 12),(R Z5064 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5624 u63 63) u127 127),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u36 Z2672 36),(R Z6560 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3589,Z7392,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3877,(R Z7717 u99 99),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),Z5238,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),(R Z5790 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2877 u127 127),Z6826,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5436,Z1361,Z1361⟩,⟨(R Z2289 u100 100),(R Z6004 u99 99),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3117,Z6976,Z3117,Z3117⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4987,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1614,(R Z5542 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6292,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3417,(R (R Z7195 u80 80) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5117 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1879,(R (R Z5649 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2697,(R Z6652 u99 99),Z2697,Z2697⟩,⟨Z3663,(R (R Z7449 u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z290,Z4114,(R (R Z7753 u28 28) u99 99),Z290⟩,⟨(R u71 Z1171 71),Z5266,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u122 122),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2929 u104 104),(R Z6849 u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4904 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1390,Z5470,Z1390,Z1390⟩,⟨(R u62 Z2367 62),Z6056,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7016 u99 99),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z677,Z5017,Z677,Z677⟩,⟨(R u65 Z1695 65),(R Z5568 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u82 Z2596 82),Z6416,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3470,(R Z7255 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z942,(R Z5155 u84 84),Z942,Z942⟩,⟨Z1934,(R Z5725 u109 109),Z1934,Z1934⟩,⟨Z2757,Z6730,Z2757,Z2757⟩,⟨Z3735,(R Z7488 u80 80),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R Z7588 u28 28),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5163 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1956,Z1956⟩,⟨Z2770,Z6737,Z2770,Z2770⟩⟩,⟨⟨(R Z296 u69 69),(R Z4171 u84 84),(R Z7768 u28 28),(R Z296 u69 69)⟩,⟨Z1183,Z5271,Z1183,Z1183⟩,⟨Z2189,(R Z5832 u109 109),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4914 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5475,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2391 126),(R Z6076 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3202 126),Z7024,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5027,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1714 36),(R Z5577 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2607 u122 122),Z6440,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3498,(R Z7265 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R Z7616 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z1046,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2806 126),Z6761,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7800 u99 99),(R u71 Z331 71)⟩,⟨Z1210,Z5294,Z1210,Z1210⟩,⟨Z2234,Z5857,Z2234,Z2234⟩,⟨(R u121 Z2962 121),Z6881,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,(R Z4952 u93 93),Z545,Z545⟩,⟨Z1471,(R (R Z5498 u63 63) u127 127),Z1471,Z1471⟩,⟨(R (R Z2450 u109 109) u127 127),Z6168,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3324,(R Z7100 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5050 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),Z5608,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2657,(R Z6508 u99 99),Z2657,Z2657⟩,⟨Z3530,(R Z7346 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7694 u28 28),(R u65 Z70 65)⟩,⟨(R Z1101 u18 18),(R Z5225 u93 93),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5772,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R Z2850 u63 63),(R Z6791 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4595,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5421 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2256 36),Z5964,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3058 121),Z6931,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4973 u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1579 u63 63),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6244,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3376,(R Z7145 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z833 u18 18),(R Z5089 u84 84),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5633,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u36 Z2678 36),Z6588,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3613,(R Z7423 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5243,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z5799,Z2157,Z2157⟩,⟨(R u40 Z2897 40),Z6833,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z436,Z4674,Z436,Z436⟩,⟨Z1372,Z5455,Z1372,Z1372⟩,⟨Z2318,Z6020,Z2318,Z2318⟩,⟨(R Z3123 u122 122),(R Z6985 u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z652,(R Z5004 u109 109),Z652,Z652⟩,⟨Z1637,(R Z5548 u93 93),Z1637,Z1637⟩,⟨Z2560,(R Z6316 u80 80),Z2560,Z2560⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨Z917,(R Z5125 u84 84),Z917,Z917⟩,⟨Z1900,Z5710,Z1900,Z1900⟩,⟨(R (R Z2718 u84 84) u100 100),Z6704,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3689,(R Z7457 u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7593 u28 28),(R u1 Z15 1)⟩,⟨Z976,(R (R (R Z5177 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨(R Z1971 u104 104),Z5736,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2777 62),(R Z6741 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7775,(R u7 Z309 7)⟩,⟨Z1193,Z5278,Z1193,Z1193⟩,⟨Z2200,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z6860,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4922,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1430 76),(R Z5482 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨(R u126 Z3302 126),Z7035,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,(R Z5032 u109 109),Z705,Z705⟩,⟨(R u36 Z1727 36),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2623,(R Z6456 u28 28),Z2623,Z2623⟩,⟨Z3505,(R Z7277 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7634,(R u1 Z39 1)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5211,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1997 7),Z5757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6771,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4514,(R Z7820 u99 99),(R u7 Z335 7)⟩,⟨Z1224,Z5300,Z1224,Z1224⟩,⟨(R Z2239 u99 99),(R (R Z5862 u63 63) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6894 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4957,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 Z1510 62),(R (R Z5505 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,Z6188,Z2454,Z2454⟩,⟨Z3333,Z7117,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5055 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1771 36),Z5613,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2663 u99 99),Z6527,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7703,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5229 u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2089 57),(R (R Z5778 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z6810,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z395 1),Z4614,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5425 u93 93),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u76 Z2272 76),Z5984,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3071,(R (R Z6939 u80 80) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z615,Z4980,Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5535 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6260,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3384,(R Z7154 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5102 u84 84) u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u36 Z1834 36),(R (R Z5637 u63 63) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2682 36),(R Z6604 u99 99),(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3619,(R Z7435 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z268,Z3963,(R Z7739 u28 28),Z268⟩,⟨(R u7 Z1149 7),Z5258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,(R (R Z5810 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2911,(R Z6840 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4707 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1379,Z5459,Z1379,Z1379⟩,⟨(R u62 Z2354 62),Z6028,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6994 u28 28) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,Z5008,Z657,Z657⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5553 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2572,(R Z6336 u80 80),Z2572,Z2572⟩,⟨Z3445,Z7244,Z3445,Z3445⟩⟩,⟨⟨Z924,(R Z5141 u84 84),Z924,Z924⟩,⟨(R (R Z1921 u69 69) u109 109),Z5714,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2729,(R Z6716 u80 80),Z2729,Z2729⟩,⟨Z3710,(R Z7465 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z7597,(R u65 Z22 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5181 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨(R u62 Z2786 62),Z6746,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4218,(R Z7781 u99 99),(R u71 Z319 71)⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z2208,(R (R Z5846 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u121 Z2954 121),(R Z6865 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4927,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,Z6120,Z2423,Z2423⟩,⟨(R u126 Z3306 126),Z7059,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),Z5038,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,(R Z5600 u109 109),Z1746,Z1746⟩,⟨Z2634,Z6472,Z2634,Z2634⟩,⟨Z3512,(R Z7298 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7649 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1075 u69 69) u93 93),Z5215,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5761 u109 109),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2825,(R Z6780 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R Z7829 u99 99),(R u7 Z339 7)⟩,⟨(R Z1231 u84 84),Z5307,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2243,Z5869,Z2243,Z2243⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4961,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R Z5511 u93 93),Z1553,Z1553⟩,⟨Z2467,Z6204,Z2467,Z2467⟩,⟨Z3351,Z7127,Z3351,Z3351⟩⟩,⟨⟨(R Z779 u12 12),(R Z5060 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1821 36),Z5618,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2668,(R (R Z6544 u28 28) u99 99),Z2668,Z2668⟩,⟨Z3572,(R Z7377 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R Z7714 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1121 82),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2117 121),Z5786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2873 u127 127),Z6816,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨(R u76 Z2281 76),Z6000,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6965,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z623,Z4984,Z623,Z623⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6280,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3390,Z7168,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1838 36),Z5643,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2686 36),(R Z6632 u99 99),(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3647,(R (R Z7444 u28 28) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z287,Z4086,(R (R Z7750 u28 28) u99 99),Z287⟩,⟨(R u71 Z1165 71),Z5263,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,(R (R Z5816 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2926,(R Z6846 u28 28),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4727 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1387,(R Z5465 u109 109),Z1387,Z1387⟩,⟨(R u62 Z2362 62),(R Z6044 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3191 62),Z7003,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z667,Z5014,Z667,Z667⟩,⟨(R u1 Z1672 1),(R (R Z5562 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u18 18),Z6404,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3456,(R (R Z7250 u28 28) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z938,(R Z5150 u84 84),Z938,Z938⟩,⟨(R u40 Z1925 40),Z5719,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2740,(R Z6724 u99 99),Z2740,Z2740⟩,⟨Z3718,(R (R Z7473 u80 80) u99 99),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R Z7605 u99 99),(R u65 Z27 65)⟩,⟨Z1023,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5747,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 Z2792 62),Z6755,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4251 u63 63) u127 127),Z7793,(R u71 Z327 71)⟩,⟨Z1203,(R Z5289 u109 109),Z1203,Z1203⟩,⟨Z2213,(R (R Z5851 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u121 Z2958 121),Z6871,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4932,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1461,Z5491,Z1461,Z1461⟩,⟨Z2432,Z6136,Z2432,Z2432⟩,⟨Z3320,(R Z7073 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),Z5043,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),Z5604,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2643,Z6492,Z2643,Z2643⟩,⟨Z3522,(R Z7325 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,Z7684,(R u65 Z66 65)⟩,⟨Z1080,Z5219,Z1080,Z1080⟩,⟨(R u40 (R u36 Z2042 36) 40),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2831,(R Z6785 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4578,Z7851,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1250 57),(R (R Z5311 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,Z5918,Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z6925 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4969 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1559,(R Z5515 u93 93),Z1559,Z1559⟩,⟨Z2481,Z6224,Z2481,Z2481⟩,⟨Z3357,(R Z7133 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z5069 u84 84),Z811,Z811⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5625 u109 109),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u36 Z2674 36),(R Z6564 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3591,Z7397,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3878,Z7727,(R u76 Z178 76)⟩,⟨(R u7 Z1135 7),(R Z5239 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u109 109),(R Z5794 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2878,(R Z6829 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4662,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5437,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,Z6005,Z2299,Z2299⟩,⟨(R Z3118 u122 122),Z6979,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4989,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1620,(R (R Z5543 u93 93) u109 109),Z1620,Z1620⟩,⟨(R u121 Z2547 121),(R Z6300 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3422,(R Z7217 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5120 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨Z2703,Z6660,Z2703,Z2703⟩,⟨Z3670,(R (R Z7450 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4119 u63 63) u127 127),(R Z7757 u28 28),Z291⟩,⟨(R u71 Z1172 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u122 122),(R Z5824 u109 109),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2930 u104 104),Z6850,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4907 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R u62 Z2368 62),Z6060,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3195 126),(R Z7018 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5569 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,Z6420,Z2598,Z2598⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z943,(R (R (R Z5156 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨(R u40 Z1936 40),(R Z5726 u109 109),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2761,Z6731,Z2761,Z2761⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z7589 u28 28),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5169 u84 84) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨Z2771,(R Z6738 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R Z297 u69 69),(R Z4178 u84 84),(R Z7769 u99 99),(R Z297 u69 69)⟩,⟨Z1184,Z5273,Z1184,Z1184⟩,⟨Z2194,(R Z5833 u109 109),Z2194,Z2194⟩,⟨(R u57 Z2940 57),(R Z6856 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4915 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1424 90),Z5476,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3207 126),Z7026,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5028 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1723 36),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2613,Z6444,Z2613,Z2613⟩,⟨Z3500,(R Z7274 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7628,Z35⟩,⟨Z1047,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),Z6762,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4430,(R Z7801 u99 99),(R u71 Z332 71)⟩,⟨Z1212,Z5295,Z1212,Z1212⟩,⟨(R Z2236 u99 99),(R (R Z5859 u63 63) u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2963 121),Z6882,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4953,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1472,Z5499,Z1472,Z1472⟩,⟨(R (R Z2451 u109 109) u127 127),Z6172,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z5051,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1767 36),Z5610,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2660 u99 99),Z6512,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3531,(R Z7353 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3861,(R Z7695 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1102 u18 18),(R Z5226 u93 93),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u40 Z2054 40),(R (R Z5773 u63 63) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2852,Z6807,Z2852,Z2852⟩⟩,⟨⟨Z387,Z4598,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5422 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2259 36),Z5968,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3059 121),(R (R Z6936 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,(R Z4975 u93 93),Z599,Z599⟩,⟨Z1584,(R Z5532 u93 93),Z1584,Z1584⟩,⟨(R (R Z2505 u80 80) u104 104),Z6248,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3378,Z7148,Z3378,Z3378⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5091 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5634,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨Z2679,Z6592,Z2679,Z2679⟩,⟨Z3614,(R (R Z7424 u28 28) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3935,(R Z7735 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5244,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z5800,Z2159,Z2159⟩,⟨(R Z2900 u64 64),Z6836,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z440,Z4682,Z440,Z440⟩,⟨Z1373,(R Z5456 u109 109),Z1373,Z1373⟩,⟨Z2320,Z6021,Z2320,Z2320⟩,⟨Z3124,Z6988,Z3124,Z3124⟩⟩,⟨⟨Z653,Z5005,Z653,Z653⟩,⟨Z1650,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1650,Z1650⟩,⟨Z2561,(R Z6320 u80 80),Z2561,Z2561⟩,⟨Z3430,Z7237,Z3430,Z3430⟩⟩,⟨⟨Z919,(R (R (R Z5126 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨Z1903,Z5711,Z1903,Z1903⟩,⟨Z2719,Z6708,Z2719,Z2719⟩,⟨Z3696,(R Z7458 u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨Z977,(R Z5178 u84 84),Z977,Z977⟩,⟨(R Z1972 u104 104),(R (R Z5737 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2780 62),Z6742,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7778 u99 99),(R u7 Z314 7)⟩,⟨Z1194,Z5279,Z1194,Z1194⟩,⟨Z2204,Z5839,Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z6861,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R Z4923 u93 93),Z493,Z493⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5483 u109 109),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2402,Z6104,Z2402,Z2402⟩,⟨(R u126 Z3303 126),Z7036,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5034 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1729,Z1729⟩,⟨Z2626,Z6460,Z2626,Z2626⟩,⟨Z3506,Z7288,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7635,(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),Z5212,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),Z5758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),(R Z6772 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4523 u109 109),(R Z7822 u99 99),(R u7 Z336 7)⟩,⟨Z1228,(R (R Z5302 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2240 u99 99),Z5863,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6897,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4958 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1515 62),(R (R Z5507 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u40 Z2459 40),Z6192,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3335,Z7119,Z3335,Z3335⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5056 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1773 36),Z5614,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2664 u99 99),Z6528,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3547,(R Z7370 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z7705 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1109 82),(R Z5231 u93 93),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2095 57),(R (R Z5782 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2858,(R Z6811 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4618 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5426 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2274,Z5988,Z2274,Z2274⟩,⟨(R Z3092 u64 64),(R Z6940 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z618,Z4981,Z618,Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5536 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6264,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3385,(R Z7155 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5104 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5638,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u36 Z2683 36),Z6616,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3620,(R (R Z7437 u80 80) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z269,Z3967,(R (R Z7741 u28 28) u99 99),Z269⟩,⟨(R u71 Z1158 71),Z5259,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z5811,Z2164,Z2164⟩,⟨Z2917,(R (R Z6841 u28 28) u99 99),Z2917,Z2917⟩⟩,⟨⟨(R Z462 u12 12),Z4714,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,Z5461,Z1381,Z1381⟩,⟨(R u62 Z2356 62),Z6032,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5556 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2581,(R Z6340 u80 80),Z2581,Z2581⟩,⟨Z3446,Z7247,Z3446,Z3446⟩⟩,⟨⟨Z926,(R Z5146 u84 84),Z926,Z926⟩,⟨(R (R Z1922 u69 69) u109 109),Z5715,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2732,Z6718,Z2732,Z2732⟩,⟨Z3712,(R Z7466 u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R Z7598 u99 99),(R u65 Z23 65)⟩,⟨(R Z993 u18 18),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R Z1976 u104 104),(R (R Z5742 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2787 62),Z6747,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4234,Z7783,(R u71 Z320 71)⟩,⟨Z1199,(R (R Z5284 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2209,Z5847,Z2209,Z2209⟩,⟨(R u121 Z2955 121),(R Z6866 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,Z4928,Z519,Z519⟩,⟨Z1450,Z5488,Z1450,Z1450⟩,⟨(R Z2425 u63 63),Z6124,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z3315 u127 127),Z7060,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨Z2635,Z6480,Z2635,Z2635⟩,⟨Z3515,(R Z7299 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7650 u28 28),(R u65 Z63 65)⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5764 u109 109),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2826,(R Z6782 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4562,(R Z7830 u99 99),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5308,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u36 Z2244 36),(R (R Z5870 u63 63) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4965 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R Z5512 u93 93),Z1554,Z1554⟩,⟨(R u40 Z2469 40),(R Z6208 u99 99),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3352,(R Z7128 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z780 u12 12),(R Z5062 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1822 36),Z5621,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2669 36),(R Z6548 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3575,(R Z7380 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R Z7715 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z5236,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z5787 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2875 u127 127),Z6821,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R u76 Z2284 76),(R Z6001 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3105,Z6968,Z3105,Z3105⟩⟩,⟨⟨Z625,Z4985,Z625,Z625⟩,⟨Z1606,(R Z5540 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3413,Z7172,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5646 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2693,(R Z6644 u99 99),Z2693,Z2693⟩,⟨Z3651,(R (R Z7445 u28 28) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z288,(R Z4090 u109 109),(R (R Z7751 u28 28) u99 99),Z288⟩,⟨(R u71 Z1167 71),Z5264,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z5819 u109 109),Z2177,Z2177⟩,⟨(R Z2927 u104 104),(R Z6847 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4730 u63 63) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R u62 Z2364 62),Z6052,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3192 62),(R Z7009 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,Z5015,Z675,Z675⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u18 18),Z6408,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3458,(R Z7253 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z940,(R Z5153 u84 84),Z940,Z940⟩,⟨(R u40 Z1926 40),Z5723,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2741,Z6725,Z2741,Z2741⟩,⟨Z3722,(R Z7483 u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,Z7608,(R u65 Z31 65)⟩,⟨Z1032,(R Z5187 u84 84),Z1032,Z1032⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5748,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2795,Z6756,Z2795,Z2795⟩⟩,⟨⟨(R u71 Z328 71),Z4319,Z7796,(R u71 Z328 71)⟩,⟨Z1205,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1205,Z1205⟩,⟨Z2216,(R (R Z5852 u63 63) u127 127),Z2216,Z2216⟩,⟨(R u121 Z2959 121),Z6872,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4933,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1464,Z5492,Z1464,Z1464⟩,⟨Z2434,(R Z6144 u99 99),Z2434,Z2434⟩,⟨Z3321,(R Z7074 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z5045,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),Z5605,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2644,(R Z6496 u28 28),Z2644,Z2644⟩,⟨Z3524,Z7332,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3854,(R Z7689 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1097 u18 18),(R (R Z5221 u63 63) u127 127),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u40 Z2044 40),Z5768,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2837,(R (R Z6786 u80 80) u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4582,Z7852,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5312 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u36 Z2250 36),Z5930,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u121 Z3046 121),Z6926,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4970 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1574,(R Z5517 u93 93),Z1574,Z1574⟩,⟨Z2486,Z6228,Z2486,Z2486⟩,⟨Z3372,(R Z7134 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R Z5070 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1826 36),(R Z5628 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2675,(R Z6568 u28 28),Z2675,Z2675⟩,⟨Z3593,(R (R Z7413 u28 28) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3879,Z7728,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z5240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2136,Z2136⟩,⟨(R u40 Z2884 40),Z6830,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5438,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,Z6007,Z2308,Z2308⟩,⟨(R Z3119 u122 122),Z6981,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R Z4990 u63 63) u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5544 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6304 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3424,(R Z7220 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5121 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1893,(R (R Z5651 u63 63) u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u100 100),Z6664,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3672,(R (R Z7451 u28 28) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z293,(R Z4146 u84 84),(R Z7764 u28 28),Z293⟩,⟨(R u71 Z1174 71),Z5268,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2935 57),Z6852,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4908 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1392,(R (R Z5472 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u126 Z2386 126),(R Z6063 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3197 126),(R Z7019 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z687,(R (R Z5020 u63 63) u127 127),Z687,Z687⟩,⟨(R u65 Z1704 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u82 Z2599 82),(R Z6424 u99 99),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3472,(R Z7258 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z958,(R (R Z5157 u84 84) u109 109),Z958,Z958⟩,⟨(R u40 Z1937 40),(R Z5728 u109 109),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2764,Z6732,Z2764,Z2764⟩,⟨Z3738,Z7572,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R (R Z7590 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨Z2772,Z6739,Z2772,Z2772⟩⟩,⟨⟨(R Z298 u69 69),(R Z4182 u84 84),Z7772,(R Z298 u69 69)⟩,⟨Z1186,Z5274,Z1186,Z1186⟩,⟨Z2196,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2196,Z2196⟩,⟨(R u57 Z2942 57),Z6857,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4918 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u76 Z1426 76),(R (R Z5480 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2394 126),Z6089,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7031,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z5029 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1724 36),(R Z5581 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2619,Z6448,Z2619,Z2619⟩,⟨Z3501,(R Z7275 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,Z7630,(R u1 Z36 1)⟩,⟨Z1049,(R Z5208 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),(R Z6764 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4442,(R Z7802 u99 99),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1217,(R (R Z5297 u63 63) u127 127),Z1217,Z1217⟩,⟨(R Z2237 u99 99),Z5860,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6891 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z575 76),Z4955,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 Z1504 62),(R (R Z5502 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2452 u127 127),(R Z6176 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3327,Z7107,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),Z5052,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1768 36),Z5611,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2661,Z6520,Z2661,Z2661⟩,⟨Z3534,(R (R Z7355 u28 28) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R Z7696 u28 28),Z88⟩,⟨(R u82 Z1103 82),(R (R Z5227 u93 93) u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨Z2854,(R Z6808 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),Z4602,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5423 u93 93) u109 109),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2269,(R Z5972 u80 80),Z2269,Z2269⟩,⟨(R u121 Z3060 121),(R Z6937 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z605,(R Z4977 u93 93),Z605,Z605⟩,⟨Z1585,(R Z5533 u93 93),Z1585,Z1585⟩,⟨(R (R Z2506 u80 80) u104 104),Z6252,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3380,Z7149,Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5096 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5635,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u36 Z2680 36),Z6596,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3615,(R (R Z7427 u80 80) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3939,(R Z7737 u28 28),Z247⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,(R (R Z5801 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2905,Z6838,Z2905,Z2905⟩⟩,⟨⟨Z447,(R (R Z4691 u63 63) u127 127),Z447,Z447⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6991,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z654,Z5006,Z654,Z654⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5551 u93 93) u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2563,(R (R Z6324 u80 80) u99 99),Z2563,Z2563⟩,⟨Z3441,Z7239,Z3441,Z3441⟩⟩,⟨⟨Z921,(R Z5138 u84 84),Z921,Z921⟩,⟨(R (R Z1919 u69 69) u109 109),Z5712,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2723,Z6713,Z2723,Z2723⟩,⟨Z3707,(R (R Z7461 u80 80) u99 99),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7595 u28 28),(R u65 Z19 65)⟩,⟨Z980,(R Z5179 u84 84),Z980,Z980⟩,⟨(R Z1973 u104 104),Z5739,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2781 62),Z6744,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4193,(R Z7779 u99 99),(R u7 Z316 7)⟩,⟨Z1195,Z5281,Z1195,Z1195⟩,⟨Z2206,(R (R Z5842 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u57 Z2947 57),Z6862,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4924,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1433 90),(R Z5484 u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2403,Z6108,Z2403,Z2403⟩,⟨(R u126 Z3304 126),(R Z7046 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5598,Z1743,Z1743⟩,⟨Z2631,Z6464,Z2631,Z2631⟩,⟨Z3508,Z7289,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7636 u99 99),(R u1 Z42 1)⟩,⟨(R (R Z1073 u69 69) u93 93),Z5213,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u71 Z2019 71),Z5759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z6776,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4530,(R Z7827 u99 99),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z5303,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2241 u99 99),(R (R Z5867 u63 63) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3018,Z6914,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z582 76),Z4959,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1516 62),(R (R Z5508 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2461,(R Z6196 u28 28),Z2461,Z2461⟩,⟨Z3337,(R Z7121 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z774,(R Z5058 u84 84),Z774,Z774⟩,⟨Z1791,Z5615,Z1791,Z1791⟩,⟨(R Z2665 u99 99),Z6532,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3548,Z7371,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7710,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5232 u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2099 57),Z5783,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,Z6812,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4619 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,(R Z5427 u93 93),Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z5992 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6942 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4982,Z620,Z620⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5537 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2522 57),(R Z6268 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3386,(R Z7156 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5105 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5639,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2684,Z6620,Z2684,Z2684⟩,⟨Z3644,(R Z7440 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z270,Z4069,(R Z7744 u28 28),Z270⟩,⟨(R u71 Z1161 71),Z5261,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R (R Z5813 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2922,(R Z6844 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R (R Z463 u12 12) u26 26),Z4722,(R (R Z463 u12 12) u26 26),(R (R Z463 u12 12) u26 26)⟩,⟨Z1384,(R (R Z5463 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z6036,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3181 62),(R Z6998 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z664,(R (R Z5011 u63 63) u127 127),Z664,Z664⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2582 u18 18),(R Z6344 u80 80),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3451,(R Z7248 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z928,(R (R (R Z5147 u63 63) u84 84) u127 127),Z928,Z928⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R Z5716 u63 63) u127 127),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3713,(R (R Z7471 u80 80) u99 99),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z7603,(R u65 Z25 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5184 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨(R u62 Z2789 62),(R Z6749 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4246,Z7791,(R u71 Z321 71)⟩,⟨Z1200,(R Z5285 u109 109),Z1200,Z1200⟩,⟨Z2210,(R (R Z5849 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u121 Z2956 121),(R Z6867 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4930,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1455,Z5489,Z1455,Z1455⟩,⟨(R Z2426 u63 63),Z6128,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3318,(R Z7061 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5041 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨Z2637,Z6484,Z2637,Z2637⟩,⟨Z3519,(R (R Z7300 u80 80) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3833,Z7654,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1078,Z5217,Z1078,Z1078⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5765 u109 109),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2828,(R (R Z6783 u28 28) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4566,(R Z7831 u99 99),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1234 u84 84),(R (R Z5309 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2245,(R (R Z5871 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3032 57),Z6923,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4966 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1555,(R (R Z5513 u93 93) u109 109),Z1555,Z1555⟩,⟨(R u40 Z2472 40),Z6212,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3353,(R Z7129 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z782,(R Z5063 u84 84),Z782,Z782⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5622,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2670,(R Z6556 u28 28),Z2670,Z2670⟩,⟨Z3579,(R Z7381 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3876,(R Z7716 u99 99),Z141⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2876 u127 127),(R Z6822 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z5434,Z1359,Z1359⟩,⟨(R u76 Z2287 76),(R Z6003 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3114,Z6971,Z3114,Z3114⟩⟩,⟨⟨Z626,Z4986,Z626,Z626⟩,⟨Z1609,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1609,Z1609⟩,⟨(R u121 Z2542 121),Z6288,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3415,(R Z7181 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5116 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1877,Z5647,Z1877,Z1877⟩,⟨Z2694,(R Z6648 u99 99),Z2694,Z2694⟩,⟨Z3661,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z289,Z4094,(R (R Z7752 u28 28) u99 99),Z289⟩,⟨(R u71 Z1169 71),Z5265,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,(R Z5820 u109 109),Z2180,Z2180⟩,⟨(R Z2928 u104 104),Z6848,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4731 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨(R u62 Z2365 62),Z6055,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3193 62),Z7013,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,Z5016,Z676,Z676⟩,⟨(R u65 Z1694 65),(R Z5566 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u82 Z2590 82),(R Z6412 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3469,(R Z7254 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z941,(R Z5154 u84 84),Z941,Z941⟩,⟨(R u40 Z1928 40),(R (R Z5724 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2744,Z6729,Z2744,Z2744⟩,⟨Z3733,(R Z7484 u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R Z7614 u99 99),(R u65 Z32 65)⟩,⟨Z1038,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1038,Z1038⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5749 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z2800 126),(R Z6757 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4365 u63 63) u127 127),(R Z7797 u99 99),(R u71 Z329 71)⟩,⟨Z1206,Z5292,Z1206,Z1206⟩,⟨Z2221,Z5855,Z2221,Z2221⟩,⟨(R u121 Z2960 121),Z6878,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z535,Z4935,Z535,Z535⟩,⟨Z1469,(R (R Z5493 u63 63) u127 127),Z1469,Z1469⟩,⟨(R (R Z2448 u109 109) u127 127),Z6148,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3322,(R (R Z7075 u80 80) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5046 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),Z5606,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2646,Z6497,Z2646,Z2646⟩,⟨Z3525,Z7335,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R (R Z7690 u28 28) u99 99),(R u65 Z68 65)⟩,⟨(R Z1098 u18 18),(R Z5222 u93 93),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5770,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2848,(R Z6787 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4587 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5418 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u36 Z2253 36),Z5956,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z3047 121),Z6928,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4971 u93 93) u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1577 u63 63),(R Z5518 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6232,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3373,(R Z7135 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),(R Z5071 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1827 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2676 36),(R Z6576 u99 99),(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3609,(R (R Z7416 u80 80) u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7729,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,Z5796,Z2141,Z2141⟩,⟨(R u40 Z2888 40),Z6831,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4670 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5442 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6008,Z2310,Z2310⟩,⟨(R Z3120 u122 122),(R Z6982 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5002,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5545 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6308 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3425,Z7225,Z3425,Z3425⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5122 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1894,(R (R Z5652 u63 63) u127 127),Z1894,Z1894⟩,⟨(R (R Z2716 u84 84) u100 100),Z6668,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3675,(R Z7453 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4150 u84 84),(R Z7765 u28 28),(R Z294 u69 69)⟩,⟨(R u71 Z1175 71),(R Z5269 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u122 122),(R Z5828 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2936 57),Z6853,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4910 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,(R Z5473 u109 109),Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z6064 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3198 126),(R Z7020 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z696,Z5022,Z696,Z696⟩,⟨(R Z1706 u99 99),(R Z5573 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u82 Z2602 82),Z6428,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3475,Z7261,Z3475,Z3475⟩⟩,⟨⟨Z961,(R Z5158 u84 84),Z961,Z961⟩,⟨Z1949,(R Z5729 u109 109),Z1949,Z1949⟩,⟨Z2766,(R Z6733 u80 80),Z2766,Z2766⟩,⟨Z3739,Z7576,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33720 ok33720)
