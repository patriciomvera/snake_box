import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s10752 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 981901281160872082) (lf 131955086458956) (lf 1161964990027153412)) (node (lf 12819095703) (lf 62129454243941) (lf 126458870415456) (lf 12819095703)) (node (lf 12550856883) (lf 3178765) (lf 12550856883) (lf 12550856883)) (node (lf 4362469408) (lf 8265123228703135580212) (lf 4362469408) (lf 4362469408))) (node (node (lf 2214731789) (lf 16711950553) (lf 1835104) (lf 2214731789)) (node (lf 11476967587) (lf 1974501) (lf 7969903243938975268876) (lf 11476967587)) (node (lf 7010591510958326464662) (lf 126454307012636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1613893) (lf 116560447045686) (lf 1613893) (lf 1613893))) (node (node (lf 12282159251) (lf 123160269275294) (lf 116561923440716) (lf 12282159251)) (node (lf 1368229) (lf 62129789796400) (lf 999917870841004112) (lf 1368229)) (node (lf 16711622837) (lf 8043735273822407524396) (lf 16711622837) (lf 16711622837)) (node (lf 12175256455500821782594) (lf 8634085132875273601078) (lf 12175256455500821782594) (lf 12175256455500821782594))) (node (node (lf 120409073885339) (lf 15504007363) (lf 8855446078252865290324) (lf 120409073885339)) (node (lf 12819226795) (lf 8121147447) (lf 12819226795) (lf 12819226795)) (node (lf 106115691405495) (lf 105565196386356) (lf 106115691405495) (lf 106115691405495)) (node (lf 5436465223) (lf 123158187999296) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 13020446866) (lf 118761551708356) (lf 126458065109076) (lf 13020446866)) (node (lf 53330676293661) (lf 1621357445551800420) (lf 9150621013826612281444) (lf 53330676293661)) (node (lf 12550824083) (lf 3211553) (lf 12550824083) (lf 12550824083)) (node (lf 869299194036617376) (lf 9150593965840568942644) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 10134659219) (lf 51683154083866) (lf 1867876) (lf 10134659219)) (node (lf 8338730055520019054755) (lf 1876141) (lf 8191210137324945391642) (lf 8338730055520019054755)) (node (lf 106115288719541) (lf 123155772080156) (lf 106115288719541) (lf 106115288719541)) (node (lf 117111747289283) (lf 126456051843126) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 14563860629) (lf 53332622835744) (lf 123158993305676) (lf 14563860629)) (node (lf 102816082649251) (lf 974931) (lf 102816082649251) (lf 102816082649251)) (node (lf 16711688377) (lf 8265123224305089069100) (lf 16711688377) (lf 16711688377)) (node (lf 129207314768067) (lf 128655075131446) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 18143888236565) (lf 57181383442500) (lf 126458065109076) (lf 18143888236565)) (node (lf 62126769446957) (lf 16712130743) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115691372703) (lf 125356405981236) (lf 106115691372703) (lf 106115691372703)) (node (lf 14966972615) (lf 1572928) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 11544002701) (lf 1777753) (lf 1736788) (lf 11544002701)) (node (lf 123705863954589) (lf 60480320979018) (lf 136354743648356) (lf 123705863954589)) (node (lf 29140413874196) (lf 3318163) (lf 29140413874196) (lf 29140413874196)) (node (lf 13624713411) (lf 128654940913716) (lf 13624713411) (lf 13624713411))) (node (node (lf 46732801187861) (lf 122060489179290) (lf 1884262) (lf 46732801187861)) (node (lf 12148056227) (lf 132507192090855) (lf 8781505956480817807402) (lf 12148056227)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 125358554316997) (lf 1490998) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 1319061) (lf 15101264032) (lf 9150639015030982262860) (lf 1319061)) (node (lf 1053944579064422562) (lf 2023635) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 34088820293658) (lf 123156845821996) (lf 34088820293658) (lf 34088820293658)) (node (lf 44535388921925) (lf 116560715481146) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 87971467575444) (lf 125909249589412) (lf 136353669906516) (lf 87971467575444)) (node (lf 1466419) (lf 8121139304) (lf 1466419) (lf 1466419)) (node (lf 864796144299327646) (lf 1474612) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1433759) (lf 66526963769429) (lf 126458870415456) (lf 1433759)) (node (lf 123708011454621) (lf 1974507) (lf 131957099724906) (lf 123708011454621)) (node (lf 828761849185206420) (lf 3252619) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14161600707) (lf 102266795671606) (lf 14161600707) (lf 14161600707))) (node (node (lf 14295474325) (lf 123710025195727) (lf 1966192) (lf 14295474325)) (node (lf 1324087980348203042) (lf 1080995317913796782) (lf 8781650082664010203198) (lf 1324087980348203042)) (node (lf 16711622839) (lf 126455380754476) (lf 16711622839) (lf 16711622839)) (node (lf 15436726471) (lf 8634031089679745056822) (lf 15436726471) (lf 15436726471))) (node (node (lf 1777825) (lf 15504023779) (lf 8634058127770183745620) (lf 1777825)) (node (lf 26391299260428) (lf 1728691) (lf 26391299260428) (lf 26391299260428)) (node (lf 102816283967642) (lf 136350985551916) (lf 102816283967642) (lf 102816283967642)) (node (lf 42336164282380) (lf 136351925076026) (lf 42336164282380) (lf 42336164282380))) (node (node (lf 2080595991) (lf 1108016365720846534) (lf 128657491050586) (lf 2080595991)) (node (lf 12282405043) (lf 136905708208312) (lf 12282405043) (lf 12282405043)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 14698586323) (lf 136352327729216) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1335443) (lf 48933972254741) (lf 1671244) (lf 1335443)) (node (lf 14966841503) (lf 66527500755045) (lf 128657893703776) (lf 14966841503)) (node (lf 12282388643) (lf 3162383) (lf 12282388643) (lf 12282388643)) (node (lf 106115691389089) (lf 9150566944242804670516) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 5436088337) (lf 136354476007636) (lf 126459138850916) (lf 5436088337)) (node (lf 11476983971) (lf 1974477) (lf 8191210134026410508308) (lf 11476983971)) (node (lf 9076653869361651925158) (lf 131951865233436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 55531042021443) (lf 119858981978166) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 12282224791) (lf 53332690018337) (lf 8634058123372137234508) (lf 12282224791)) (node (lf 1450149) (lf 62129789599792) (lf 118754235842640) (lf 1450149)) (node (lf 16711622837) (lf 8265096202707324796972) (lf 16711622837) (lf 16711622837)) (node (lf 120410416455883) (lf 123157516910646) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 837756402579759250) (lf 15504007331) (lf 123159530176596) (lf 837756402579759250)) (node (lf 16040452263) (lf 7986798647) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405487) (lf 112162266251316) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449731147) (lf 126456722931776) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 1155085) (lf 118761551708308) (lf 128657088397396) (lf 1155085)) (node (lf 53330676293649) (lf 1621361843598311524) (lf 126459138850916) (lf 53330676293649)) (node (lf 1482805) (lf 3260711) (lf 1482805) (lf 1482805)) (node (lf 106115221553312) (lf 123157382692916) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 10403094675) (lf 50033282596890) (lf 128658296356966) (lf 10403094675)) (node (lf 1351717) (lf 1679533) (lf 972878685722574886) (lf 1351717)) (node (lf 12416639157) (lf 136349911810076) (lf 12416639157) (lf 12416639157)) (node (lf 125908377182403) (lf 128655075131446) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 1319063) (lf 53332220182560) (lf 125358016593996) (lf 1319063)) (node (lf 837765199746654370) (lf 974899) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 2039993) (lf 9150566939844758159404) (lf 2039993) (lf 2039993)) (node (lf 1053955576194228418) (lf 131953610063926) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 18143888236557) (lf 57181383442468) (lf 9150639019429028773972) (lf 18143888236557)) (node (lf 16174686383) (lf 16577781943) (lf 16174686383) (lf 16174686383)) (node (lf 105015911309487) (lf 126455917625396) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040714439) (lf 8043735284817523802176) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 13691617421) (lf 6510288981) (lf 126458467762266) (lf 13691617421)) (node (lf 12953329823) (lf 60480320978986) (lf 128658296356966) (lf 12953329823)) (node (lf 3557064724) (lf 3178857) (lf 3557064724) (lf 3557064724)) (node (lf 14161584323) (lf 9150666023434607001652) (lf 14161584323) (lf 14161584323))) (node (node (lf 12147925139) (lf 120410617757850) (lf 131957099724906) (lf 12147925139)) (node (lf 15369281699) (lf 132507192058063) (lf 8191327243009885143088) (lf 15369281699)) (node (lf 136902151184567) (lf 100067101294636) (lf 136902151184567) (lf 136902151184567)) (node (lf 1468229558850871362) (lf 9150503894947532996662) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 12416458901) (lf 6913040483) (lf 128656551526476) (lf 12416458901)) (node (lf 26941055131685) (lf 2023603) (lf 26941055131685) (lf 26941055131685)) (node (lf 104466155454634) (lf 125355869110316) (lf 104466155454634) (lf 104466155454634)) (node (lf 44535388872717) (lf 123157785346106) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 87971467575436) (lf 1892455) (lf 123159932829786) (lf 87971467575436)) (node (lf 3691421747) (lf 8121139288) (lf 3691421747) (lf 3691421747)) (node (lf 864796144299262110) (lf 9150503893848021368884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 696403) (lf 125357211287616) (lf 696403) (lf 696403)))) (node (node (node (lf 1695903) (lf 136904298930389) (lf 128657893703776) (lf 1695903)) (node (lf 15101075617) (lf 1925349) (lf 136355146301546) (lf 15101075617)) (node (lf 99517749035156) (lf 3187075) (lf 99517749035156) (lf 99517749035156)) (node (lf 15235342531) (lf 105565330604086) (lf 15235342531) (lf 15235342531))) (node (node (lf 14295670933) (lf 123710025195679) (lf 2031736) (lf 14295670933)) (node (lf 15503515811) (lf 1080995317913600174) (lf 8191327254005001420868) (lf 15503515811)) (node (lf 12953526453) (lf 131952938975276) (lf 12953526453) (lf 12953526453)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051))) (node (node (lf 972878685320429716) (lf 15369789635) (lf 8855419056655101018196) (lf 972878685320429716)) (node (lf 97318390292621) (lf 135255098540210) (lf 97318390292621) (lf 97318390292621)) (node (lf 1564735) (lf 7822239241346715402292) (lf 1564735) (lf 1564735)) (node (lf 43985633050636) (lf 1523770) (lf 43985633050636) (lf 43985633050636))) (node (node (lf 12819112095) (lf 1108016365720846502) (lf 131956025983066) (lf 12819112095)) (node (lf 12550840499) (lf 136905708208312) (lf 12550840499) (lf 12550840499)) (node (lf 4362584112) (lf 8634031088580233429044) (lf 4362584112) (lf 4362584112)) (node (lf 14295916739) (lf 116561923440716) (lf 14295916739) (lf 14295916739))))) (node (node (node (node (lf 1597587) (lf 48384216547396) (lf 123159530176596) (lf 1597587)) (node (lf 1318945) (lf 66528037642343) (lf 131956428636256) (lf 1318945)) (node (lf 12282388627) (lf 3277079) (lf 12282388627) (lf 12282388627)) (node (lf 106115624272048) (lf 119858847760436) (lf 106115624272048) (lf 106115624272048))) (node (node (lf 1812111379) (lf 1794139) (lf 131956697071716) (lf 1812111379)) (node (lf 12013887651) (lf 1974445) (lf 972878684648833046) (lf 12013887651)) (node (lf 9076626847213796245654) (lf 1277980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 100066162565266) (lf 53332622901328) (lf 9150566957436944203852) (lf 100066162565266)) (node (lf 1400875) (lf 62129386946608) (lf 999917871512141912) (lf 1400875)) (node (lf 1581241) (lf 8634031084182186917932) (lf 1581241) (lf 1581241)) (node (lf 120410282221763) (lf 125356540198966) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 981886983818403986) (lf 15772442819) (lf 125358553464916) (lf 981886983818403986)) (node (lf 16040583343) (lf 974903) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405471) (lf 116560312827956) (lf 106115691405471) (lf 106115691405471)) (node (lf 13893198023) (lf 131954281152576) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 42334217805837) (lf 117112082825364) (lf 131955623329876) (lf 42334217805837)) (node (lf 10625612834976808796176) (lf 1925227) (lf 128658162139236) (lf 10625612834976808796176)) (node (lf 3557179428) (lf 3293511) (lf 3557179428) (lf 3557179428)) (node (lf 1597507) (lf 125356405981236) (lf 1597507) (lf 1597507))) (node (node (lf 12013756563) (lf 122060489244874) (lf 131956831289446) (lf 12013756563)) (node (lf 29140078338053) (lf 1080992568731861164) (lf 8191327237512327004198) (lf 29140078338053)) (node (lf 12416639157) (lf 98967589650476) (lf 12416639157) (lf 12416639157)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 14563942551) (lf 15101313240) (lf 9150621000632472748108) (lf 14563942551)) (node (lf 1053937981860438178) (lf 811059) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1531963) (lf 119858310889516) (lf 1531963) (lf 1531963)) (node (lf 1053962173398221003) (lf 136351656640566) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 15944730714125) (lf 55531914428452) (lf 128657088397396) (lf 15944730714125)) (node (lf 12953460909) (lf 2039929) (lf 12953460909) (lf 12953460909)) (node (lf 105015911309471) (lf 131953475846196) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040845519) (lf 116561118134336) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 112161730035853) (lf 8120901717) (lf 131956025983066) (lf 112161730035853)) (node (lf 12953329821) (lf 58830449360938) (lf 131956831289446) (lf 12953329821)) (node (lf 101167217918116) (lf 3309929) (lf 101167217918116) (lf 101167217918116)) (node (lf 15235326147) (lf 131953475846196) (lf 15235326147) (lf 15235326147))) (node (node (lf 117110136283283) (lf 1826911) (lf 1917034) (lf 117110136283283)) (node (lf 12148121765) (lf 132507192058031) (lf 130854232637520) (lf 12148121765)) (node (lf 1515703) (lf 116559775957036) (lf 1515703) (lf 1515703)) (node (lf 127007486173379) (lf 112162400469046) (lf 127007486173379) (lf 127007486173379))) (node (node (lf 1777813) (lf 7181475939) (lf 136353133035596) (lf 1777813)) (node (lf 26391299309580) (lf 1859795) (lf 26391299309580) (lf 26391299309580)) (node (lf 104466155454618) (lf 126455380754476) (lf 104466155454618) (lf 104466155454618)) (node (lf 43985633099844) (lf 126456320278586) (lf 43985633099844) (lf 43985633099844))) (node (node (lf 86321998758028) (lf 61029942616163) (lf 125358956118106) (lf 86321998758028)) (node (lf 3959873587) (lf 16712122584) (lf 3959873587) (lf 3959873587)) (node (lf 864796144030826654) (lf 112162266251316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6107603027) (lf 126456722931776) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1695919) (lf 15101272277) (lf 131956428636256) (lf 1695919)) (node (lf 1335331) (lf 1925325) (lf 136355548954736) (lf 1335331)) (node (lf 101167217803412) (lf 3219847) (lf 101167217803412) (lf 101167217803412)) (node (lf 14161633475) (lf 105565330604086) (lf 14161633475) (lf 14161633475))) (node (node (lf 117110136348821) (lf 123160269373646) (lf 8265096220299510841420) (lf 117110136348821)) (node (lf 15503646887) (lf 1974385) (lf 972885278631592004) (lf 15503646887)) (node (lf 12953526453) (lf 1409068) (lf 12953526453) (lf 12953526453)) (node (lf 58829979623499) (lf 116560447045686) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1269787) (lf 15369789603) (lf 9150566961834990714964) (lf 1269787)) (node (lf 3154468903) (lf 8121147495) (lf 3154468903) (lf 3154468903)) (node (lf 35738356244535) (lf 8264961099116549947444) (lf 35738356244535) (lf 35738356244535)) (node (lf 13758980237) (lf 136351925076026) (lf 13758980237) (lf 13758980237))) (node (node (lf 12819095707) (lf 1108012517094375590) (lf 136354072559706) (lf 12819095707)) (node (lf 12148170915) (lf 16711876792) (lf 12148170915) (lf 12148170915)) (node (lf 4362584096) (lf 9150539922645040398388) (lf 4362584096) (lf 4362584096)) (node (lf 14295916691) (lf 126457528238156) (lf 14295916691) (lf 14295916691))))) (node (node (node (node (lf 1597603) (lf 48384216547348) (lf 125358553464916) (lf 1597603)) (node (lf 53330676293663) (lf 66528037642341) (lf 136354475212896) (lf 53330676293663)) (node (lf 12550824099) (lf 3195163) (lf 12550824099) (lf 12550824099)) (node (lf 106115624272032) (lf 8634085131775761973300) (lf 106115624272032) (lf 106115624272032))) (node (node (lf 1812127763) (lf 51683154083914) (lf 136354743648356) (lf 1812127763)) (node (lf 15235113123) (lf 1876173) (lf 972878684917268506) (lf 15235113123)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 55531042021381) (lf 125356540198966) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 10805764245) (lf 53332622901280) (lf 119860458373196) (lf 10805764245)) (node (lf 58827831877675) (lf 16175186096) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711688377) (lf 116559775957036) (lf 16711688377) (lf 16711688377)) (node (lf 120410416439491) (lf 126456051843126) (lf 120410416439491) (lf 120410416439491))) (node (node (lf 1286173) (lf 1876069) (lf 9150621005030519259220) (lf 1286173)) (node (lf 1450033) (lf 16712130791) (lf 1450033) (lf 1450033)) (node (lf 106115691372719) (lf 123157382692916) (lf 106115691372719) (lf 106115691372719)) (node (lf 14966972619) (lf 136352327729216) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 9887797112474236461060) (lf 118761551593620) (lf 136353669906516) (lf 9887797112474236461060)) (node (lf 10805829789) (lf 58830516477995) (lf 131956697071716) (lf 10805829789)) (node (lf 3557179412) (lf 3244363) (lf 3557179412) (lf 3557179412)) (node (lf 13356277955) (lf 9150639001836842729524) (lf 13356277955) (lf 13356277955))) (node (node (lf 1220629) (lf 122060489244826) (lf 136354877866086) (lf 1220629)) (node (lf 55528894341157) (lf 62129856929895) (lf 972878685991010346) (lf 55528894341157)) (node (lf 12953526455) (lf 100067101294636) (lf 12953526455) (lf 12953526455)) (node (lf 116561924366530) (lf 136351656640566) (lf 116561924366530) (lf 116561924366530))) (node (node (lf 1777815) (lf 15101313184) (lf 126457528238156) (lf 1777815)) (node (lf 1053944578930204834) (lf 64877763379250) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 34088820293674) (lf 8634085127377715462188) (lf 34088820293674) (lf 34088820293674)) (node (lf 1679437) (lf 105565599039546) (lf 1679437) (lf 1679437))) (node (node (lf 15944663597068) (lf 57181383196708) (lf 131955623329876) (lf 15944663597068)) (node (lf 16174817457) (lf 66528373178456) (lf 16174817457) (lf 16174817457)) (node (lf 864796144299327662) (lf 136351522422836) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 62128917192781) (lf 119859653066816) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1216014783430770704) (lf 8120967257) (lf 1785946) (lf 1216014783430770704)) (node (lf 15100813469) (lf 1071985919098699946) (lf 136354877866086) (lf 15100813469)) (node (lf 101167217918100) (lf 3285391) (lf 101167217918100) (lf 101167217918100)) (node (lf 13624729795) (lf 136351522422836) (lf 13624729795) (lf 13624729795))) (node (node (lf 12147990677) (lf 6510338139) (lf 136355548954736) (lf 12147990677)) (node (lf 15369412773) (lf 1080995317913796814) (lf 130854232637544) (lf 15369412773)) (node (lf 16711622839) (lf 123156845821996) (lf 16711622839) (lf 16711622839)) (node (lf 13826056386) (lf 8265096208204882935862) (lf 13826056386) (lf 13826056386))) (node (node (lf 14564139157) (lf 7181492323) (lf 8265123246295321624660) (lf 14564139157)) (node (lf 24741830492172) (lf 1859763) (lf 24741830492172) (lf 24741830492172)) (node (lf 104466155389082) (lf 128654404042796) (lf 104466155389082) (lf 104466155389082)) (node (lf 43985633099788) (lf 131953878499386) (lf 43985633099788) (lf 43985633099788))) (node (node (lf 2214846491) (lf 57731273252903) (lf 126458467762266) (lf 2214846491)) (node (lf 3691405331) (lf 16712122552) (lf 3691405331) (lf 3691405331)) (node (lf 860289795624386718) (lf 8043735278220454035508) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 745555) (lf 128655746220096) (lf 745555) (lf 745555)))) (node (node (node (lf 13825851550) (lf 16711885013) (lf 136354475212896) (lf 13825851550)) (node (lf 2886000675) (lf 1925293) (lf 8191210129628363997196) (lf 2886000675)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 8338874188302428700867) (lf 112162400469046) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 1252030385236402194) (lf 123160269373598) (lf 9150539935839179931724) (lf 1252030385236402194)) (node (lf 127005875298467) (lf 62129454063665) (lf 8191327255104513048646) (lf 127005875298467)) (node (lf 1515701) (lf 112161729380396) (lf 1515701) (lf 1515701)) (node (lf 58829979639883) (lf 119858981978166) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10404224882845128286226) (lf 15772475619) (lf 119860995244116) (lf 10404224882845128286226)) (node (lf 11745452199) (lf 991351) (lf 11745452199) (lf 11745452199)) (node (lf 35738356211759) (lf 100067638165556) (lf 35738356211759) (lf 35738356211759)) (node (lf 112713499443340) (lf 116561118134336) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 14966579355) (lf 9076870067985174806694) (lf 125359358771296) (lf 14966579355)) (node (lf 12148170899) (lf 3227907) (lf 12148170899) (lf 12148170899)) (node (lf 35738289045536) (lf 116560312827956) (lf 35738289045536) (lf 35738289045536)) (node (lf 14698569923) (lf 128656551526476) (lf 14698569923) (lf 14698569923))))))
set_option maxRecDepth 524288 in
private def p10752 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb2410c820503420bcc16582dd08ee09640db459d81ba117a2ccc0dd0ac2115a14ac2a70b320a5410c856f83ea081c017856f02110a5614a8215059b13441e142958202120c0fa8449037a135402e8159018a0a54166859b8b2e043a121c243030116662cd859901ba1324236459b81ba11022ccc0dd08c5162e0fa858b040e01742cbc02f0211162e0cd8375037a0e42207c40f09c209fc00381af04e1107e0fa84d4881f0b5c12e827e86cf0d9c1b78364835b107c1098217081d041e0018201035903260838152815302a4064801e883f101410a841e8b0b07bc1b144ef83ce0902084c01300e9041e08381090011037606e82b983f20ae403084d78466079c16dc019048106b6083825d05b5037621080dd082e10d40d6823703ee135c20140dd81ba13bc107847c89df162c11b830b048e017427740dd8b0a165c1508417035a068420181bd01ba10e22cbc58b0611161623c82a708a60a8424c81ef042e08dc122456f80ba0c2a0dbc56f04e1020e13e827b03d606da00cc0190106139a290c0c50b091426174810102a6028c284420f843e083a088c08502fd035e08880d7001614822cac02f0b27021403845918afa1232044c0e90111075e0f7800d03ad163e07482c28b1b096413845558aaa0a9c05245878b0e01c22c5c211041d02ce05984ce8b130b7c17843c18aee0f02107c039041d154e10f85008a1304e42a9426d815e09b226fc50903a9098e175826305b502fe16a82d1017d09fe0ac84df02a902fe05f827e85df0844177458582b6055a136c1110b0a09b22c3c02f0a4516160d0802f0419160e29184d1005e0844105458182020ba416d4545876a1514227457f84aa152c198457d834a0ffa284c05d018a0562186c23709ad00fe01f830c82670404284816105d204cc0518122811302240c0457b85d6049209bc2eb026d15e61748137826e0bda086c0af02190c0617183008aef02bc090422f84061442066c2d30a5d02960668013014615640308073003a006c0e38009045e01d427380a505a2011c0298095024a05d22bac10102c205522b9c0af08cd033600180050199076600681d88ae30b74179456f815604322b6c1bb03a9149e0f985268ad70b9c13f4569843e082a2b3c21709a1159603e81728ac7086420d426984321072129c253050209a227cc2df09f1147e018851e8ac30854184455f8062148a2aec031021d156e268835e86df08641b7453583e614ca28ac2830a2905260a48534863b0a0428141cd82760c720c8c1cd039607e40c8820c8ab307340e58007033a0c6406740cd819a00740e5455780c208c22aac061045e0b640ac42b980c20ae22a9c1010245039e04280e7031515460a582f68a9f0b9c297454d85ae09f2233c1a50a21113621882af086910be23381a50899109e1408287085d1096213842508450ae60fc822e81bf098c00440a38146037a15bc2b7003a0ae22a5c0f3059d132e06384ca8a9302bc089454783ea08122a2c0f30a65150e174813305ed15060a582fc8a7f0ba417b453d81e607cc181424f84b209f2048c091049d061e09881868a1b01ec286453b802601ca29cc0ff006a046a148c2af04ae0a4229bc0b5023914d610f82f88a670b8c12b82ce8a630b9c17b452f828a0bda296c1ef048914ae04d818a8a53026c0c34527834a0812264c1bd09911496017851e8a4703cc0874521805e01d2135c25504d5147e10c83108a3b030c0c5414f818e053a28dc0a5014e0b6a06dc0db0025146603d801e8a2f07ac0dc4515850e10b2212c28505061092289c1f50451144612a826c8a1f03a40bd450d81c2007a285c26105d60b6a0edc00d03b514260b0810102a5141e11082fc8a0b07cc10982068a07094c13540ed81da062a280c14705f913fe01b811689fb02d408a44fb807604f408b44dd81c205d226cc1f904190c7605b811c86370a1c178431980c208ba18ac0ef03150c4610382c985920bca184c2df05e50246048801e860b084401c820a85ff03a406a40a1814203320f2c1ef03ad075612a8294833707d4115401783c6005a0cbc19b03320b6a0cac0f90229064e040801e811b0c14184808c82a3059400f40b98106039426c409f81ea0542013c09f0172009a093c19503260b6a090c0f30219008609082d3024d003e010800e81bb07bc0ea40018632000200bc31b002d00fe188831480030bfc0004027804e00fa012c0770049017e0cb81e4804b0094034805e813f037404f430385ca0b3a00bc303002d0c5e02b8250861707dc11b8228860f04d4091430185060bc203cc1f5059d01ae04c818a801f01dc0358017001e0c0c18d8300807f01e401f4305863a0c1a05cc305062e0c2a04fc09f017105c605b84dc82df05c400c816e89f3085c17944f783e6081a27ac0f9022d0bee09c82fa89e300dc27844f3803a0902278c0fb0287050c08b44ef810a00e403844ed827e13ae07d803b022d13a604c825089cf05540ab81070199139607080ca81bf037c06644e383e60812270c15502b2028426fc0e10199137609d811489b703ec08a41e583ca06da26cc1ed003d08fe17382fa847b08fc00d823c89af06f411344d5837a08aa269c2d10272088417c4461842e085423044d185c20bca267c1fb03fa0022266c2f305960432265c0f502ba053a264c23703ee089a263c2170749) (ReplayFast.packedGroup 6 0xb640aa815902ca058c06280a3003e070c2ab81ed03d215ac00c400f80c2000411a801305aa0b64151815502b209fc27080c50146038400783bb0152070c2ab81ed03d202fc00cc1e7061a1212007c061046a0b640ac80c50032090a000c017001e04cc00084f1015a0534033817908ea12341c683c503ee08dc079853309160c2c173802302921192012c0610546011a000c001001e02b403a802480ef153c23b4025826605340bc8067004a11e4236830b046e008a012c17900ce095404e807101b2144c011c2130a0a091c122802500ee008c04640d983360ef206bc0f30605027612a823700e30efc29e845e809b02bc18e4001801e04cc278835f00020e141858095009a0174038400185ca0e4412a822500c208d40f882d903f2056413f837f018a0274109820503aa0b3c0d281a3034e03dc0f3800103c60c3c0e040ad801e08d4168852e80eb052416881388097084c2934047812a14ea007c047002e003c025847508961324246404b801e011c2788075015a012c2648391015e04842bc83c8815b0dd4229833f015e0c2c090851100ba0ed40d0810105d2083c0c14075808e105a025c4c906ad00e60f7824a801706ec07480d9001614440d081de801f003c02e80470616105a007c04b008e005c27882a3039e0fcc1c6848f091a0d4c23a80e9046e07dc1148227037e003c1e2810105d214240c1815b0072164c0bf400f81d20b942a581210a1e060414780ad02be003c17f404b89e20a8c02380750096056c284815502ae03c4062810f015e035a09cc0390ad1043e199834d03ee0b942a5825506ad012e151810f02020ba409c81590306028c01c8125009601c2087c1b703ba03cc087817c83bb0f2c19980e9015e05fc04280d9001601ca0dbc39d07de06dc1fb4075872a0d8419680e9009a01d4038800b010a0bfc290817e809b00bc01c850506fd011e026801380c208d416882d902b2028c08480a500320b7409c8013024a011c039404d80c2080416882d902b2028c118801905ba04e40ee8125009a0124038423180c2080416c81f902aa056406281f1002e08c40e1850d00e200bc21a82490482084c232424980c2090e2b682308483081c23240a580c20294118423580c2135c18c41dd85b20b4417d808f80c20b74047801903b9080603082330632070c16d41dd8462077403941e784aa0a4a0dbc255033703cc0fb8302830709fc0ac8003000e080428d408b834a151a00bc2a70336005c03082c90032060c04582dd05b213bc1194183859208d40308019048200740f384e70a7608cc0c182d105ed066e00b806101f6138401b811a82f702dc088c13f09b5042e09f84fe81bb04f427f40cd8342014e05b8270802f0a9c06e841101ba005c0db80fb081e017420b8403083e10d200bc01709e20dc200bc0dd0216092400b82a700a60184066840e80a710d406e82a700a60a840884137828e0c52088c05d01ba042c1248017054e044409b854f06dd04de20f8416822303740858249002e0a9c22982a70a9e150c220844703ea1512083c1ef0819014e20780f10b35005e11a801700c20b2400c82a701160b7416980528117018411a82a705d2014e29d810900a60bda00bc235002e0b9c2a840178542005c088823501ba0a9c083836f011607d409b8495089e0d541fa83c7083e03a402e835a826f05ec079813682f714cc09bc3cb05220ed2083c0dd020e0174185808b888e11ec23b834d07de07bc157858e810f0b4c17b4017822208d417680dd04ce0a841218273026e0a9c23683f706ae12642298479079203a40f782c505860d6c0c0817b05160174045808702be0c4c00b819a826f04dc11a42438542037412182a708da0fdc1ab849908a6124c23c83c901d207bc17181f5058a0b0c13a854a84870a8406e82a7020e017423683f706ae126423c80e9048615ba1b7c44108be11a42378291837a0a4203dc2dd00f614ea16ec15909ba0552088c23501ba0444099846309060f0c079852f05ce14d4240411185ba0a9c1f8835105421214074835b078604040aa815b022214ea1adc0f3021e0602083c10105d209fc0038106861b0abc24042dd80c2017406e82a709060b74224841f08e50b7622b843d059707dc26a423581ba0a9c0db82a1049208d41b9837d07120e4c0f7836f05b90a562b3835a846b0a5406e81b700c20924164823506fe0c341bf8219048d0a5606e829504930a9c06e81b7054209242438471093a11540f7821305b909260db82cb059208d415382a106ee01842ba80dd04920864123830d810a1494038424988820c340f78249077a02142c3430d88c20c321bbc1b700c20a9c1658575078603cc2cd42cb85960e3c1bb410f8b2a043a16ec06105ba092a1c7c2a7036e0a841c782c8877705d4273438f81ba11c411a849d08aa07bc109824486ef0b2c243430d89a20eea165c1b700c20a9c06e82c905420c341bb815b05960d1c1f6850f08dd0dde030801909e6139a186c06105420fc41a8848501d2060416ec0850a750b2e10c859706210b260308555046106de0db82c9070603742b08376859303740db82c906fa0a9c1b9838903ea0c341c742c9836e0374164837f0432037415381b70b160dfa164c0dd052b15841bc41b7854e06dc14a847c8487090c28942958936121c2648454836f0a542cc859d0432)) (q (ReplayFast.packedGroup 6 0x129a04fc0f901be027a01ac1190412037c046818f0115002601a800880830414020409f8116065c046409b820e0fea034c43b00cf0ec40b480690852019c0548371054a15dc19e406785c2026c033406982da048c0ba83b107b60fa419284d1042205f404f812100d2148c1b8417582ba01c20b6c3b102d6006409984d082d7158420841698876049e093858882bb085420841278852049c21c412382ba0e6c0ae8123079d05761ed815d076105961b581638aee0ce20b0c4f9083102ee10e81208107133c05d808282330b5408c4019843a00620afc0fb027e13f203bc07707b105660ad8158820f041c2024159827a14a20abc03700f102a60ab80a902b2038621c8287085102a605480e082af055c0acc0e1043e10ea0abc2df05de0382054c0590151038601d84fb05b2082a032c0e100c905560728176825b133c106407b825a067403d4151842a0dfa098c2d305ae09ea040c32904320c9a032c2d305b20202016c02d00c9035e0e280d68017099c00540a582620292081c10304c505360c781990419052610a84e281c70964127827901c607b415d4145844215020a1c497093a0abc24d412d825a00ca03ec07d02e9050608a82d305f104e60f782c4826710ec094c2170841049e143843a801f003c206412382ba0fa2090c13f01ef00ec10582d903f607f407b411b827e009208cc1fb0119044e13882d702350436072851881a3109428a8427086d020628d80d0808b0204022410b824e002201fc1b3007e0a22084c42f0911029e15880a681ef036408c40f182ba053a075c1410a610376169854c81b702f413e82d70245035e00281ff00c708cc031822c8137026c05440d3880e0a0c204407f82560652031c07f00c5032e01d811c817f025405440af856609ea056c141016e021e0438114806701240048033022d029e12f827a814b024c0b48188814704a427a409d8252065204cc563081501060208124812f03ac15a82c6811f0964046c2eb017a020a045c2eb04f901d603a83f880f703e4285407981f6045a03bc3d304320f4200ec01d01950186030835880eb0f740ae83cc80e70e841d28219075d01c626883b080cf06b417940618936031c1ee4057866e086419a404981fa03fc004403d835600f2023c103020a002201ec03d0a72046c07e8008804b00dc08e401b87ce0f7c10c83e08027058c0a840018002025c009400b8002002c04b82510001006604b82508017000410e83090015005e06c81148017002c00b810101f6027200bc00105a6088417a400b8016005c00c80250036011c2938450808f000404c825501ba011c045808d0695011e222837303ee035c1d98161030d006e000800b002e006404c8061003500960058017003211ac21f802500ba0184165845c804b000404c801b82b2042403980db062e062a00cc471003600640458454803701840ac801b05ba0004030827f021205640518007014a025c11c82510396012402b823305a2049200dc001003608ec2ac8556802f00041568017013204da00bc01700c20094023846d0b22151a023c4430a4e1162012c01700c213c402381f7002e0174012808b067e0dd42bb85790769011e223834d08be15cc1c2402589aa110200bc00102aa09fc0ac807b014e134c2c0400b8876002c000809900270884128400b886a0a8c00b843900160b9c19e80130861002e01282250306017419e81f507d2081c115802f001602ac057811b06e10096151846f004a0b9c1a3801308d10096112818300ba0d1c1f681f70456002c05580af06fe050408a40178546005c0128479082a0d340098076804b01840aa816302ca009200bc2a3002e14240ad816b02da00941f7834d0a1e11ea00bc08f08f20954047801700e207cc103802f02860e1200bc2a3002e14240ad816b02da009422d83410a1e0faa012c001003e070c11c8556802f023c22f401385020abc02340018002005c07b847e800301d401280fb00020e1c1a781010781000601282d900020c14056400180f202b40008075004a0404033801306860cc41a482e103ea15fa009c023002501e6000825500ea009408080fb01e20d741bc82e100ce01e41c040ad800201d40128101059901d601282d900ea0c14056407580ea009408080fb000202b410c837b077215dc1a240ad804a040400080ad00eb034c03a800104aa009408080f105b209b405f40d38002009408080fb042e156a03ac0750002009408080f1021a02fe10b80d280eb0004012810101f6085c05f829480cf01d4012c0f70906000403382b901ee009416f831b0546121206fc26101bd019e07b848301ee042c000846300ce0d42085c0f702160e2a087c1a9041903de27c8000813b0e5c04e835881b302c400440d389a20cca05fc55b09a2019c19940ad89a20f22054c145062902762bb83cc8003000421d408d88ce02bc1c1407585b208d2033c0af0a9208bc266404784d60b0406981e6804702bc2888203022500662938444801f06942004001801e000400b847e801f00042418001001e04cc011400f801e000400c804702020096239844903ee06f401240478002008e278802280330004278800f0046040415183f108e60d4400c81f7004b137c115402386a20f0c2bb838a80330e2c24280af0015004e2bb83b6801f01840008017001e009411a82ad05aa) (ReplayFast.packedGroup 6 0x1405680b7023a045416980fd053600640678075002a16340d7818f01c601541264005800a0bf40344007843a03da002c003044201a2001c0050546002417e80030012003c00280eb056e05bc00380b1003608f40918051009e12e2002c009015a10a400980ab0006001421a840308ce1042009c0870011001e02a811c80070a7400185410011000e0018009015a00140d8800704ca0a640758013005607240ff819e8057084421c842100a214b4201401b81ae00ca00ac143056e01842584011854201a2004c43b00220062002c00f02de00ec065811701620b6407f80350ad201d4004802b000a0054016801b047a12a4251849f00da0caa002c02b000a018c0e38190806b032c05b82ed00d1007621d842908620c041d84005800a0724031401383720074009403184de1242013c49d09361244213826a804b126c22a847108ce124200dc487046e11f2007c03d0276003c00d806b0186009200dc00f003600dc09d800f0146047408b80c301fe02540c4804500b5006e0138222801f009c007401380be015a007c13b001e011c01e809d09b6004614d8068801f02d400880b1016e0304061813b008e00f42958035044606b414e81b10026017c00d818d0392014411e84b3098212ec25684c5097e0afc13b81e1001e00fa009c03d0026034426184bd0062100a009c13b0036097c01181b5030a004c2728297021a062a02bc517052d00d609e80c3006a062c0c284f500f2024c0aa82c6808f0064023405385d60c1a028c417046e1082027c44d087101261d48281074d011e21d803d827a0bf409e82f705a6015408b403580a21472018c1d103a61282015c1fb021d009e09d80650151008e0cf82d104f9008617681268013002406c811c803704fc001c049000500660058588800700cc0018016801b03ec26d800d00fa1382006c0fb09b602840a9400b85da003400c80d10552003400c800b05da0344038801900360a140238019001a002c219802705da034405b802107ca132c08880568043002c00682ed003203440b8803105ae013c06681488037003400c806f05da0344005842d08560ce400d83fd0042009c17680d1016e04fc26d805701ea132c0a7815907c5008605b841903de075c09f81db037606f426d81a10826014c08982d50041006e00c800d05da0a9c0684019854200f2005c01b05da049c154800b0046006403940238016003400d8035004e008c142805d0865008e0058067001a006c0378035004e0b84176812708560ce41fe82f30b0608440fc802b0046104a039c00d0036009c0b082850119019e00d82ed054e049a02ec0f30a6607c42c1401b854a006a01ec00d007a10c200dc2a1003600f614184288037003400f82a10035008e0de81a103b1002e0058023050a10e2011c00d0861002e152800d001600d41b5828305420da2005c00b001a008c10a804e8047003415080d30542008c005401b87520594211400b801a002c2b8836a8017003400584d1004d002e00d803d00160a84214403d801a007c2b883a90812157c190401b803600f40a88211001a019c013805701e6013c2ae806f09d201cc1428047086601741f2407388560ce402e83e280df0c84142832280cf007c17682a100cd015e1eb828507a9009e00f83a9050a0eb200dc00d003e0bb4033803d00ae0d9c03980770132009c02e801b017e013c1348219050a106202ec0f301e1009e1768367003e01cc0798081004e157414282a1081900f6268803c809f1024142840c807b003400f85710751003600682a9001a0bb41528126801b05ac176804f024e003404180b7007900360b5800d0176013c176816b003e049c153805d05c204a4179400d801a05ac027806e801b007c0b5804f05da049c153808b05be0eac19783ad07360c7c1cf808f01d20bcc006815b042200ac06a81ab018a031c064839880bb0eac19783ad063e0e7c02e83a4811f0cbc1d6850f073500f601e858c811b159c20e408b82d60bb402781270062020e027816b011601be17082ed024e0bcc108802b06e205ac176804f024e06ac12c80830b05017600681ef03ca076c0dd81bd03420e8c26c81f9046600bc02e806e809f0a84027408b803e0ec2027c04f02d602ec214801f011a0ec2027c01f05da019c0b5804f011610a4276808d867a15dc1b8408b803e131a041c2d1010501c605b811a806300c40e68171035603f40044065816e032a027c01f00e1008e214843500460cf2023c285067500d61b6828506d500c605b8030805700d40598208803f00ac142816b003e011c0d5808f0861011e0b5802b050a10c408c820902060154096402b805610e201ac27105aa0822018c2710226096c12e800880570a8400f402788320c84204851f06d5007e214801f050610c2010c063005608ca00fc065003e08440ae8135017a0bac0208034803f038400f8047017a0bac09a8021004e0874027812502620acc15a80b908220c4401880910649007e09780ef017a0bac0208021014a037c0b380af003d01960328370808f03841768133004204d417682eb017a009c1118055009e049406e814d008d008609a80bd05d60c1c06d8021026207ac02182b5003d019609a80bd05d6010404f4027826a02f425582eb0082029c08f80df011a022c13d81b5032e0ad40c9810100ca159425284af004e))) (q (q (ReplayFast.packedGroup 4 0x4c21c800d801a0012009c2bd051a00140a3854f009e004a010c5430009006600285010422003c1b1852706c90026011838a800b10ec00c843b000a0a6401040058876002421d80050761007600e8038804716141b6401f81da0164280401d81ce04e200dc281087100161708004802f0ec400ac579001210ea002c00505e100360a3800c80270adc25b401186d60a041b4400d85fa016409b400b8296087c11f400782c60ea2002c29b0015000e001800d01f6001409582eb017a15ec27a807f005202c4085801700f6065c003400d8006003c09f800501f20bac05e857b00a60104021817301be039413d4003800615e4002400380060a8c0068011002a02ac05b802680230a74001c13f000615e4009800d0022005405580b70049004e09f80030a7e003414d8011002a02ac14c8012802b04fc03f80028027034401881090a061242008c03b027e13d4001400d800a002600f8588800b04fc001c00302ae0012003c2610045001600184ff05a60bdc001807100d1000e0018079000a01542a0400580060014003817b0039001e0af800f0532025c0064005800601e42758005005e104417e821109ed0016001817b02d1000e00182a9000602d403481410006015429b4003800600142838010800b001c1538004800f000c003800f02de) (ReplayFast.packedGroup 3 0x2615582a5001210e414f8403084207bc0258411087200140a5800b056e113425a4009828a0012003c0050012001c152829f05520aac214800d0a9e10aa006c3ff08720014280821104a6051c076857d010a102c01c821b0835001e00480050a020844007854f028e003421c800707220a7414d836308520044009801d0715004e002850104360062003c021000a153c0098429000e004c214800d0872013419e401380120a6c21a40098042003c00280130a9e051c0068439003e002415384290092004400d8162801300840068439000a153c1468147089a0adc00783b10862095c28384b50012154c29e809a8027)) (q (ReplayFast.packedGroup 1 0x2421482a108720aa414d833d086a005c00283250002132c1ed4005800a02240a2842080030024214800505520a6c000400980120cf400a85770761) (ReplayFast.packedGroup 0 0xc1b8800707d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10752 : (runProg 5 (evenMask 217) (s10752,get4 s10752 0) p10752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h68 h76 h84 h104 h107 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u67 := (R (R (R (R Z4510 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u69 := (R (R (R (R Z4512 u36 36) u63 63) u100 100) u127 127)
  have u43 := (R (R (R (R (R Z5679 u36 36) u63 63) u100 100) u107 107) u127 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s10752 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z2131 u107 107),(R (R Z5660 u36 36) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z748 71),Z2667,(R (R Z5846 u63 63) u127 127),(R u71 Z748 71)⟩,⟨(R u121 Z1274 121),Z3372,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5390,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u7 Z336 7),(R u76 Z2287 76),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),(R u7 Z336 7)⟩,⟨(R u65 Z843 65),(R u126 (R u118 Z2809 118) 126),Z7023,(R u65 Z843 65)⟩,⟨Z1388,(R (R Z4997 u36 36) u100 100),Z1388,Z1388⟩,⟨Z1712,(R (R Z5444 u36 36) u100 100),Z1712,Z1712⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z2452 u107 107) u127 127),(R (R Z5716 u63 63) u127 127),(R u76 Z522 76)⟩,⟨(R u84 (R u68 Z999 68) 84),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7843 u104 104),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u84 Z1435 84),Z5269,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z1893 u5 5),Z5490,(R Z1893 u5 5),(R Z1893 u5 5)⟩⟩,⟨⟨Z635,(R u121 Z2547 121),Z5771,Z635⟩,⟨(R u71 Z1169 71),(R u57 Z3022 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1580,(R (R Z5351 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u7 Z1984 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2183 u110 110) u122 122),(R (R Z5667 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z774,(R (R Z2689 u20 20) u36 36),Z5855,Z774⟩,⟨(R u121 Z1280 121),Z3470,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1657 u128 128),Z5401,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R (R Z5697 u36 36) u63 63) u100 100) u127 127),(R u65 Z415 65)⟩,⟨Z859,(R u126 (R u118 Z2816 118) 126),Z7367,Z859⟩,⟨Z1421,(R (R Z5041 u63 63) u127 127),Z1421,Z1421⟩,⟨Z1743,(R (R Z5449 u36 36) u100 100),Z1743,Z1743⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z5737 u63 63) u127 127),(R u76 Z576 76)⟩,⟨Z1060,(R u57 Z2940 57),Z1060,Z1060⟩,⟨(R u76 Z1439 76),Z5285,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z1914,(R (R Z5505 u63 63) u127 127),Z1914,Z1914⟩⟩,⟨⟨Z653,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5782 u63 63) u127 127),Z653⟩,⟨Z1197,(R u121 Z3048 121),Z1197,Z1197⟩,⟨Z1585,(R (R Z5357 u36 36) u100 100),Z1585,Z1585⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z2242,(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z788,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5862 u63 63) u127 127),Z788⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3756,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u65 Z1692 65),(R (R Z5414 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨Z459,(R (R Z2345 u110 110) u125 125),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),Z459⟩,⟨(R u84 Z892 84),Z2852,Z7659,(R u84 Z892 84)⟩,⟨(R u76 Z1426 76),Z5215,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R (R Z2506 u104 104) u110 110) u128 128),Z5748,(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1075 u69 69),(R u121 Z2956 121),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5297 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z1925,(R (R Z5522 u36 36) u100 100),Z1925,Z1925⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z2610 u116 116) u122 122),(R (R Z5788 u63 63) u127 127),(R (R Z701 u94 94) u110 110)⟩,⟨Z1235,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z1235,Z1235⟩,⟨(R Z1602 u127 127),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2083,(R (R Z5637 u63 63) u127 127),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z2254,(R (R Z5688 u36 36) u100 100),(R u71 Z330 71)⟩,⟨Z800,(R u126 (R u118 Z2800 118) 126),(R (R Z5870 u63 63) u127 127),Z800⟩,⟨(R Z1338 u122 122),Z3854,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u65 Z1700 65),(R (R Z5419 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u76 Z479 76),Z2429,(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),(R u76 Z479 76)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z2873 u127 127),Z7795,(R (R Z938 u3 3) u20 20)⟩,⟨(R u76 Z1430 76),(R (R Z5253 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),Z5469,(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R u121 Z2535 121),Z5764,(R u76 (R u68 Z590 68) 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u121 Z2963 121),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5312 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5530 u36 36) u100 100),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u7 Z716 7),(R Z2660 u116 116),(R (R Z5834 u63 63) u127 127),(R u7 Z716 7)⟩,⟨(R u121 Z1265 121),(R (R Z3120 u122 122) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1606,Z5375,Z1606,Z1606⟩,⟨(R u121 Z2115 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2151,(R (R (R (R Z5662 u36 36) u63 63) u100 100) u127 127),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z2668,(R (R Z5849 u63 63) u127 127),(R u71 Z751 71)⟩,⟨(R u121 Z1276 121),Z3382,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1638,Z5395,Z1638,Z1638⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z2289 u100 100) u107 107),(R (R Z5693 u36 36) u100 100),(R u7 Z343 7)⟩,⟨(R u65 Z849 65),(R u126 (R u118 Z2812 118) 126),Z7142,(R u65 Z849 65)⟩,⟨Z1389,(R (R Z4999 u36 36) u100 100),Z1389,Z1389⟩,⟨Z1720,(R (R Z5446 u36 36) u100 100),Z1720,Z1720⟩⟩,⟨⟨(R u76 Z525 76),Z2461,Z5728,(R u76 Z525 76)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7844 u104 104) u116 116),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u76 Z1436 76),Z5270,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z1899,(R (R Z5493 u63 63) u127 127),Z1899,Z1899⟩⟩,⟨⟨(R Z646 u69 69),(R u121 Z2548 121),(R (R Z5773 u63 63) u127 127),(R Z646 u69 69)⟩,⟨(R u71 Z1174 71),(R u57 Z3033 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1581,(R (R Z5352 u36 36) u100 100),Z1581,Z1581⟩,⟨(R u7 Z1993 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z2185 u110 110) u122 122),(R (R Z5668 u36 36) u100 100),Z247⟩,⟨Z778,(R (R Z2690 u20 20) u36 36),(R (R Z5856 u63 63) u127 127),Z778⟩,⟨Z1288,Z3503,Z1288,Z1288⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5402 u63 63) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5698 u36 36) u100 100),(R u65 Z418 65)⟩,⟨Z864,(R u126 (R u118 Z2818 118) 126),(R Z7593 u28 28),Z864⟩,⟨(R u84 Z1422 84),(R (R Z5056 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z1746,(R (R Z5450 u36 36) u100 100),Z1746,Z1746⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z5742 u63 63) u127 127),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1070 u69 69),(R u57 Z2941 57),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5290,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z1920 u69 69),(R (R Z5507 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩,⟨⟨Z654,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5784,Z654⟩,⟨(R u84 Z1215 84),(R u121 Z3059 121),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1590,(R (R Z5358 u36 36) u100 100),Z1590,Z1590⟩,⟨(R u71 Z2022 71),Z5609,(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u43 Z2243 43),(R (R Z5682 u36 36) u100 100),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u76 Z790 76),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5865 u63 63) u127 127),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3793,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u65 Z1694 65),Z5415,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z2346 u110 110) u125 125),(R (R Z5702 u36 36) u100 100),(R u76 Z469 76)⟩,⟨(R u84 Z894 84),Z2857,Z7727,(R u84 Z894 84)⟩,⟨Z1427,(R (R Z5221 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z1788 u3 3) u36 36),Z5462,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩⟩,⟨⟨(R u76 Z584 76),(R u57 Z2509 57),(R (R Z5749 u63 63) u127 127),(R u76 Z584 76)⟩,⟨Z1077,(R u121 Z2957 121),Z1077,Z1077⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5302 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z1937,(R (R Z5525 u36 36) u100 100),Z1937,Z1937⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z2613,(R (R Z5822 u63 63) u127 127),(R (R Z702 u94 94) u110 110)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1603 u127 127),Z5371,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5642 u63 63) u127 127),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z2280,(R (R Z5689 u36 36) u100 100),(R u71 Z331 71)⟩,⟨(R u76 Z803 76),(R u126 (R u118 Z2803 118) 126),(R (R Z5871 u63 63) u127 127),(R u76 Z803 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z3866,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u65 Z1701 65),(R (R Z5431 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u76 Z482 76),Z2431,(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),(R u76 Z482 76)⟩,⟨(R u84 Z947 84),(R Z2875 u127 127),Z7812,(R u84 Z947 84)⟩,⟨(R u84 Z1431 84),(R (R Z5255 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z1871,Z5470,Z1871,Z1871⟩⟩,⟨⟨(R u76 Z595 76),(R u121 Z2541 121),Z5765,(R u76 Z595 76)⟩,⟨Z1105,(R (R (R u121 Z2964 121) u122 122) u125 125),Z1105,Z1105⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R (R Z5531 u36 36) u63 63) u100 100) u127 127),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u71 Z739 71),(R Z2661 u116 116),(R (R Z5836 u63 63) u127 127),(R u71 Z739 71)⟩,⟨(R u121 Z1268 121),(R (R Z3121 u116 116) u122 122),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5378,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2117 121),(R (R Z5653 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5665 u36 36) u100 100),(R u65 Z32 65)⟩,⟨Z758,Z2671,(R (R Z5851 u63 63) u127 127),Z758⟩,⟨(R u121 Z1277 121),Z3427,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5396 u63 63) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z2295,(R (R Z5695 u36 36) u100 100),(R u1 Z392 1)⟩,⟨(R u65 Z854 65),(R u126 (R u118 Z2813 118) 126),(R Z7253 u28 28),(R u65 Z854 65)⟩,⟨Z1391,(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨Z1729,(R (R Z5447 u36 36) u100 100),Z1729,Z1729⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z2475 u46 46) u64 64) u176 176),Z5730,(R (R Z545 u67 67) u107 107)⟩,⟨Z1023,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7849 u116 116),Z1023⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5273,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z1902,(R (R Z5498 u63 63) u127 127),Z1902,Z1902⟩⟩,⟨⟨(R Z650 u69 69),(R u121 Z2550 121),(R (R Z5778 u63 63) u127 127),(R Z650 u69 69)⟩,⟨(R u71 Z1175 71),(R u57 (R u43 Z3034 43) 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1582,(R (R Z5353 u36 36) u100 100),Z1582,Z1582⟩,⟨(R u71 Z2016 71),(R (R Z5595 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z2187 u110 110) u122 122),(R (R Z5669 u36 36) u100 100),Z267⟩,⟨(R Z779 u12 12),Z2719,(R (R Z5859 u63 63) u127 127),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3649,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1659,(R (R Z5407 u63 63) u127 127),Z1659,Z1659⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z2342 u110 110) u125 125),(R (R Z5699 u36 36) u100 100),(R u65 Z430 65)⟩,⟨Z881,(R u118 Z2821 118),Z7627,Z881⟩,⟨(R u76 Z1423 76),(R (R Z5207 u63 63) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z1755,(R (R Z5451 u36 36) u100 100),Z1755,Z1755⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z2501 u104 104) u110 110) u128 128),Z5745,(R u76 Z579 76)⟩,⟨(R Z1072 u69 69),(R u57 Z2946 57),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1447,(R (R Z5291 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z1921 u69 69),(R (R Z5508 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩⟩,⟨⟨Z657,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5785 u63 63) u127 127),Z657⟩,⟨(R u84 Z1219 84),Z3071,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1591,(R (R Z5360 u36 36) u100 100),Z1591,Z1591⟩,⟨(R u71 Z2023 71),(R (R Z5616 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u43 Z2245 43),(R (R Z5684 u36 36) u100 100),(R (R Z298 u66 66) u69 69)⟩,⟨(R u76 Z796 76),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5867 u63 63) u127 127),(R u76 Z796 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z3799,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u65 Z1695 65),(R (R Z5416 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨Z476,Z2401,(R (R (R (R Z5704 u36 36) u63 63) u100 100) u127 127),Z476⟩,⟨(R u84 Z901 84),Z2858,(R (R Z7762 u28 28) u104 104),(R u84 Z901 84)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5248 u36 36) u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z1803,(R (R Z5463 u63 63) u127 127),Z1803,Z1803⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R u57 Z2512 57),(R (R Z5752 u63 63) u127 127),(R u76 (R u68 Z587 68) 76)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u121 Z2961 121),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5306 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5527 u36 36) u100 100),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z2614,(R (R Z5827 u63 63) u127 127),(R (R Z703 u94 94) u110 110)⟩,⟨(R u57 Z1248 57),(R (R (R Z3118 u116 116) u122 122) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1604 u127 127),(R (R Z5372 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2089 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),(R u76 Z2281 76),(R (R Z5690 u36 36) u100 100),(R u71 Z332 71)⟩,⟨Z811,(R u126 (R u118 Z2806 118) 126),(R (R Z5872 u63 63) u127 127),Z811⟩,⟨(R (R Z1340 u94 94) u122 122),Z3868,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u65 Z1703 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨Z485,(R (R Z2448 u107 107) u127 127),Z5710,Z485⟩,⟨(R u84 Z952 84),Z2878,(R Z7813 u116 116),(R u84 Z952 84)⟩,⟨(R u76 Z1432 76),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z1879,(R (R Z5472 u63 63) u127 127),Z1879,Z1879⟩⟩,⟨⟨Z599,(R u121 Z2542 121),Z5766,Z599⟩,⟨(R u7 Z1141 7),(R u57 Z3020 57),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1554,Z5320,Z1554,Z1554⟩,⟨(R u118 Z1960 118),(R (R Z5586 u63 63) u127 127),(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩,⟨⟨(R u71 Z745 71),(R Z2663 u116 116),(R (R Z5837 u63 63) u127 127),(R u71 Z745 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z3123 u116 116) u122 122) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5380,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2119 121),(R (R Z5658 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5666 u36 36) u100 100),(R u65 Z33 65)⟩,⟨Z768,Z2677,(R (R Z5852 u63 63) u127 127),Z768⟩,⟨(R u121 Z1279 121),Z3443,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5399,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5696 u36 36) u100 100),(R u1 Z398 1)⟩,⟨(R u65 Z856 65),(R u126 (R u118 Z2815 118) 126),(R Z7358 u28 28),(R u65 Z856 65)⟩,⟨Z1392,(R (R Z5020 u63 63) u127 127),Z1392,Z1392⟩,⟨Z1732,(R (R Z5448 u36 36) u100 100),Z1732,Z1732⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z5731 u63 63) u127 127),(R u76 Z573 76)⟩,⟨Z1032,(R (R (R Z2929 u104 104) u116 116) u128 128),Z1032,Z1032⟩,⟨(R u84 Z1438 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z1908,(R (R Z5502 u63 63) u127 127),Z1908,Z1908⟩⟩,⟨⟨Z652,Z2560,Z5781,Z652⟩,⟨Z1182,(R u121 Z3046 121),Z1182,Z1182⟩,⟨Z1584,(R (R Z5356 u36 36) u100 100),Z1584,Z1584⟩,⟨(R u71 Z2018 71),(R (R Z5596 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z2188 u110 110) u122 122),(R (R Z5670 u36 36) u100 100),(R Z269 u5 5)⟩,⟨(R u76 Z785 76),Z2738,(R (R Z5861 u63 63) u127 127),(R u76 Z785 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3665,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u65 Z1689 65),Z5413,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨Z440,(R (R Z2344 u110 110) u125 125),(R (R Z5700 u36 36) u100 100),Z440⟩,⟨Z882,Z2826,(R Z7648 u28 28),Z882⟩,⟨(R u84 Z1425 84),(R (R Z5210 u36 36) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5452 u36 36) u100 100),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5746 u63 63) u127 127),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1074 u69 69),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5294,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z1924,(R (R Z5509 u36 36) u100 100),Z1924,Z1924⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z5787 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1226 84),(R (R (R Z3092 u58 58) u64 64) u188 188),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1601 u127 127),(R (R Z5361 u36 36) u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2044,(R (R Z5631 u63 63) u127 127),Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u43 Z2248 43),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u76 Z797 76),(R Z2771 u125 125),(R (R Z5868 u63 63) u127 127),(R u76 Z797 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3823,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u65 Z1698 65),(R (R Z5417 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u76 Z478 76),(R u43 Z2402 43),(R (R Z5705 u36 36) u100 100),(R u76 Z478 76)⟩,⟨(R u84 Z905 84),(R Z2872 u127 127),(R (R Z7768 u28 28) u116 116),(R u84 Z905 84)⟩,⟨(R u84 Z1429 84),(R (R Z5251 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z5466,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩⟩,⟨⟨(R u76 Z588 76),(R u57 Z2518 57),Z5761,(R u76 Z588 76)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u121 Z2962 121),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5309 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5529 u36 36) u100 100),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u7 Z707 7),Z2623,(R (R Z5831 u63 63) u127 127),(R u7 Z707 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z3119 u116 116) u122 122) u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1605 u127 127),Z5374,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5649 u63 63) u127 127),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R u76 Z2284 76),(R (R Z5691 u36 36) u100 100),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨(R u1 Z823 1),(R u126 (R u118 Z2807 118) 126),Z7006,(R u1 Z823 1)⟩,⟨Z1341,(R (R Z4954 u36 36) u100 100),Z1341,Z1341⟩,⟨Z1706,(R (R Z5443 u36 36) u100 100),Z1706,Z1706⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z2450 u107 107) u127 127),Z5715,(R (R Z514 u3 3) u12 12)⟩,⟨Z958,Z2897,Z7827,Z958⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5267 u63 63) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z1885,(R (R Z5487 u63 63) u127 127),Z1885,Z1885⟩⟩,⟨⟨(R Z620 u5 5),(R u121 Z2544 121),(R (R Z5767 u63 63) u127 127),(R Z620 u5 5)⟩,⟨(R u71 Z1167 71),(R u57 (R u43 Z3021 43) 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1558,(R (R Z5326 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5588 u36 36) u100 100),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩⟩,⟨⟨(R u71 Z746 71),Z2665,(R (R Z5842 u63 63) u127 127),(R u71 Z746 71)⟩,⟨(R u121 Z1271 121),Z3321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5381 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2126 121),(R (R Z5659 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10752 ok10752)
