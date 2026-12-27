import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060679764) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 16107913328) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 7231790286609372577804) (lf 4899512329) (lf 4899512329)) (lf 140203773452495)) (node (node (lf 42334217805837) (lf 109956800512024) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123812) (lf 139651667624012) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 828753600967917590) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 46731190542357) (lf 864776898415689756) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 1026943868396666976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769369) (lf 7969930285327948841008) (lf 66526963769369) (lf 66526963769369)) (lf 3162463)) (node (node (lf 103914654638221) (lf 1035926877187506228) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 134704671424600) (lf 869298094524989600) (lf 869298094524989600)) (lf 1876195) (lf 12080734260))) (node (node (node (lf 1597575) (lf 139653278654564) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1144024269400375360) (lf 125906229436549) (lf 125906229436549)) (node (lf 972888033719779464) (lf 891813890684928012) (lf 972888033719779464) (lf 972888033719779464)) (lf 2007251)) (node (node (lf 1187975) (lf 131948912214040) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 123151745466452) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 7674737329858134196246) (lf 114912724066449) (lf 114912724066449)) (lf 3293467)) (node (node (lf 47832447000599) (lf 8855446047466539712540) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1103464381204840456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 7969930296323065118788) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424633)) (node (node (lf 4228112407) (lf 8855473082258443518004) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7305577260705321746440) (lf 46734412161093) (lf 46734412161093)) (lf 1892455) (lf 1080963975187660854))) (node (node (node (lf 11074084997) (lf 1080949679992307736) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 1026926276210622528) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 7969714097152671875092) (lf 44535388921869) (lf 44535388921869)) (lf 2007229)) (node (node (lf 3288473613) (lf 139653009899544) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 125352379449428) (lf 132504104607919) (lf 132504104607919)) (node (lf 119860928987282) (lf 7969732118148251156512) (lf 119860928987282) (lf 119860928987282)) (lf 3424565)) (node (node (lf 48929945329673) (lf 17047060524) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 108861046964236) (lf 106115691372719) (lf 106115691372719)) (lf 140202833862815) (lf 98965106622488)) (node (node (lf 35736342732825) (lf 17047224384) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 828750301493461000) (lf 1630279) (lf 1630279)) (lf 8121016421) (lf 16107266160))) (node (node (node (lf 1630343) (lf 1035927976698888216) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 1026930672914841672) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 7305793440084505690132) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 1543675923) (lf 8412526031313100505116) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 125352379449430) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 972878685588357156) (lf 66526426882133) (lf 66526426882133)) (lf 3195211)) (node (node (lf 981871590588432522) (lf 123157382692916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028256) (lf 118757322850326) (lf 175926223028256) (lf 175926223028256)) (lf 1585320401054597152) (lf 810733703893778460)) (node (node (lf 1008894837821505680) (lf 704596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 972878683709308936) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15168258218) (lf 139651399090183)))) (node (node (node (node (lf 286731) (lf 126452897726550) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 131956428636256) (lf 15369281699) (lf 15369281699)) (node (lf 5973286921) (lf 7305586270103599759372) (lf 5973286921) (lf 5973286921)) (lf 7584211025)) (node (node (lf 95118293082253) (lf 109959216431128) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 1026940575498928204) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192781) (lf 7969741119849947774998) (lf 62128917192781) (lf 62128917192781)) (lf 3211543)) (node (node (lf 46732801187861) (lf 8855355975473992138780) (lf 46732801187861) (lf 46732801187861)) (node (lf 170428463505430) (lf 1080987063925211232) (lf 170428463505430) (lf 170428463505430)) (node (lf 1835225) (lf 972885284000301124) (lf 1835225) (lf 1835225)) (lf 3440993)) (node (node (lf 8117288054694580748428) (lf 1026919677798563892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 98965106884660))) (node (node (node (lf 1335443) (lf 139653412872294) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1144026468423663680) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175202411205714526218) (lf 5903633724897170210836) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859795)) (node (node (lf 1302667) (lf 123151745466392) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8053768276) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353737) (lf 828750302701420570) (lf 132506252353737) (lf 132506252353737)) (lf 3244321)) (node (node (lf 86871553228934) (lf 8855464061865049227292) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953526453) (lf 96766150443016) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 8191291226307494019142) (lf 14832853149) (lf 14832853149)) (lf 3539321)) (node (node (lf 10805829783) (lf 139650057306164) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 5903633718300100444168) (lf 112713432342723) (lf 112713432342723)) (lf 61029808136231) (lf 13422911560))) (node (node (node (lf 13221601413) (lf 94563637493784) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1080969471739166784) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 8191102047635353419796) (lf 114912724082885) (lf 114912724082885)) (lf 140204310388927)) (node (node (lf 5436088337) (lf 139653278367768) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 139653412601940) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681532436) (lf 8191102054232423186464) (lf 186922681532436) (lf 186922681532436)) (lf 3359031)) (node (node (lf 10330573015638421438472) (lf 94566053740588) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117023) (lf 1103486372243030036) (lf 140200686117023) (lf 140200686117023)) (lf 1008928926708908190) (lf 1138712)) (node (node (lf 53330676293657) (lf 14631370824) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 7969732104954111623176) (lf 56630687883331) (lf 56630687883331)) (lf 8121016393) (lf 2080907))) (node (node (node (lf 9731907717) (lf 13690830872) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 1008916275747618888) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7674737328758622568468) (lf 6375989323) (lf 6375989323)) (lf 3514795)) (node (node (lf 10403094675) (lf 1144013271868014620) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 139653412601942) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348761) (lf 972878685722574886) (lf 53332287348761) (lf 53332287348761)) (lf 3260753)) (node (node (lf 15944730714125) (lf 17047126068) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 1103486373048336416) (lf 106115691421857) (lf 106115691421857)) (lf 123710025179297) (lf 85770967351324)) (node (node (lf 1008911880453062800) (lf 15435874388) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 7674728314962298044424) (lf 48933166964805) (lf 48933166964805)) (lf 17114734831) (lf 112159246434380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126458468032614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 15301804132) (lf 12148121765) (lf 12148121765)) (node (lf 119311039013063) (lf 828750301761896460) (lf 119311039013063) (lf 119311039013063)) (lf 132507191877809)) (node (node (lf 112711552966797) (lf 1080976068271767576) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8486529206778466173004) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 891813891356016662) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326231)) (node (node (lf 810733704834072708) (lf 1080949679992766492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 1035953266674679908) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 972891881070067792) (lf 122610379350219) (lf 122610379350219)) (lf 3342697)) (node (node (lf 8117414157133615890572) (lf 139652607934516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 828739306377019400) (lf 13624729795) (lf 13624729795)) (lf 1876069) (lf 98965107179572))) (node (node (node (lf 872488965) (lf 17046757496) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1080969471202082880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980291) (lf 7305586274501646270484) (lf 13758980291) (lf 13758980291)) (lf 2007269)) (node (node (lf 1695879) (lf 8053768216) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 14630715476) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 7305658335394219212826) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227943)) (node (node (lf 18143619768341) (lf 1144046257217339420) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 1103490769484300296) (lf 12953559197) (lf 12953559197)) (lf 1826911) (lf 3383707)) (node (node (lf 12819095707) (lf 8855301946572114755638) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 7010438362724686807048) (lf 112713432342661) (lf 112713432342661)) (lf 131407143297191) (lf 1138774))) (node (node (node (lf 1105927) (lf 12080021528) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 109956934828104) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 7969786154746709934100) (lf 112713566560397) (lf 112713566560397)) (lf 140204243271870)) (node (node (lf 11879456909) (lf 131949449314328) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 125358956118102) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 7305793446681575456800) (lf 48934106488855) (lf 48934106488855)) (lf 3440961)) (node (node (lf 87421711769747) (lf 8855473077860397006892) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287656622) (lf 87970996813846) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1144036915530023070) (lf 9328820248)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768226848774) (lf 8191102041038283653128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121098313) (lf 109960223162440))) (node (node (node (lf 106507) (lf 15033171992) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1026930674257133640) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 7969930269934786052116) (lf 14027448523) (lf 14027448523)) (lf 3227913)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1080989269525135460) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332425) (lf 7969786166841337839658) (lf 53332287332425) (lf 53332287332425)) (lf 3391829)) (node (node (lf 1279039888305586188) (lf 1144019870548492340) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171377) (lf 130852622024736) (lf 106115557171377) (lf 106115557171377)) (lf 123709890896033) (lf 1080949679992307723)) (node (node (lf 11476967587) (lf 15033172054) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 7969885227341442498568) (lf 5436416071) (lf 5436416071)) (lf 132507192058031) (lf 139651667558407)))) (node (node (node (node (lf 1335429) (lf 1035953267681312868) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 17047535718) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013001) (lf 7305658327697637818380) (lf 119311039013001) (lf 119311039013001)) (lf 132507124760752)) (node (node (lf 7527046286980976582794) (lf 14630420504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 1035940072535146572) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 7305766419586253045782) (lf 123709085573321) (lf 123709085573321)) (lf 3162395)) (node (node (lf 810733704834072708) (lf 85769960734748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 1080990362460094566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 7969885257028256448574) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 4228128799) (lf 1144037462734798900) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 5903624711100845686792) (lf 15235375299) (lf 15235375299)) (lf 134155788370116) (lf 12214919222))) (node (node (node (lf 1409392645) (lf 10469212184) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 8855446067257749012544) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 7969687075554907602964) (lf 14698504387) (lf 14698504387)) (lf 16577781943)) (node (node (lf 7600842271574581133446) (lf 1026943867054456856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1080987063388209236) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906933904) (lf 972878684917268506) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178801)) (node (node (lf 48930482233367) (lf 7084369473998944649260) (lf 48930482233367) (lf 48930482233367)) (node (lf 864795044384964764) (lf 122054918258696) (lf 864795044384964764) (lf 864795044384964764)) (lf 123710025195727) (lf 9060679691)) (node (node (lf 14966841503) (lf 14631305280) (lf 14966841503) (lf 14966841503)) (node (lf 918844288368394372) (lf 828747002958528520) (lf 918844288368394372) (lf 918844288368394372)) (lf 1071983720075411622) (lf 15033524320))) (node (node (node (lf 581639) (lf 1080962874132037656) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 1080973869248577608) (lf 101166882259080) (lf 101166882259080)) (node (lf 990906280989769924) (lf 936849887495585812) (lf 990906280989769924) (lf 990906280989769924)) (lf 3162371)) (node (node (lf 14026940553) (lf 8486276978811053899804) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 123153356161110) (lf 12282405043) (lf 12282405043)) (node (lf 1540279456911376406) (lf 7969885240535582031904) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3162439)) (node (node (lf 711654513434574986) (lf 109963242962996) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019320927797406) (lf 12349259798) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 53332287299617) (lf 126452897726488)) (node (node (lf 123705863938193) (lf 126457528238156) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486189767) (lf 882806691161735176) (lf 127007486189767) (lf 127007486189767)) (lf 16040681643) (lf 1026930675263766600))) (node (node (node (lf 1155211) (lf 2080792) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 1144040762611908680) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 7305631311597431685142) (lf 13893198023) (lf 13893198023)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 17046929436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 139653413552230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 972878686393663536) (lf 48933972287513) (lf 48933972287513)) (lf 3359063)) (node (node (lf 103914386186389) (lf 8486421107193269551156) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 12349423658) (lf 869299194305118384) (lf 869299194305118384)) (lf 1013431976714698912) (lf 1035922481355735084)) (node (node (lf 12013887651) (lf 983126) (lf 12013887651) (lf 12013887651)) (node (lf 4899528713) (lf 8191291192222633558024) (lf 4899528713) (lf 4899528713)) (lf 16040911055) (lf 123154362794068))))) (node (node (node (node (node (lf 155653) (lf 17046757460) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 1785976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 7453151215494289850380) (lf 5973352521) (lf 5973352521)) (lf 140203773452463)) (node (node (lf 80999653353768227677749252) (lf 109956934729752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1035940071327055948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 7231871356900223533078) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 29138736029701) (lf 1144019868937879580) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 8855473106447699329120) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 8781623053369664536624) (lf 66526426767385) (lf 66526426767385)) (lf 3318163)) (node (node (lf 121506840682637) (lf 1080962874132299828) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 14497022040) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 864790093561856052))) (node (node (node (lf 1204363) (lf 1080990363466727526) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 8412634137495366893632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211819656) (lf 972878683977744396) (lf 972891882211819656) (lf 972891882211819656)) (lf 2023651)) (node (node (lf 1302673) (lf 8053751832) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 125351037157460) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 7969885235038023893014) (lf 132506252353741) (lf 132506252353741)) (lf 3391773)) (node (node (lf 84022336846697872777953286) (lf 1008892086491807772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 82472499068936) (lf 106115288719541) (lf 106115288719541)) (node (lf 999919527894007962) (lf 8191291225207982391364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3449251)) (node (node (lf 6375596055) (lf 1035926878395613236) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 7674512142180183867400) (lf 55530505183301) (lf 55530505183301)) (lf 7449927751) (lf 100064618807350))) (node (node (node (lf 13221568645) (lf 85769960259608) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 8855473088855513284672) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 8191075026037589147668) (lf 42336231399437) (lf 42336231399437)) (lf 1810621)) (node (node (lf 2214731785) (lf 1035953265466703896) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 139653278367828) (lf 12953460909) (lf 12953460909)) (node (lf 186922882998340) (lf 828753601639006240) (lf 186922882998340) (lf 186922882998340)) (lf 3473717)) (node (node (lf 48930482233353) (lf 8486367059599694495788) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372703) (lf 1103464382010146836) (lf 106115691372703) (lf 106115691372703)) (lf 140202699612367) (lf 98965375057944)) (node (node (lf 53328528777241) (lf 112163608428616) (lf 53328528777241) (lf 53328528777241)) (node (lf 47833655337027) (lf 7305631303900850290696) (lf 47833655337027) (lf 47833655337027)) (lf 6913040457) (lf 1106040))) (node (node (node (lf 9739988966106397196292) (lf 1080963973643681816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452195) (lf 1080973869248593992) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 7453367392674450538516) (lf 6376005711) (lf 6376005711)) (lf 3260675)) (node (node (lf 1812111379) (lf 8486313007608072929308) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 139653278367830) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 7674737337554715590692) (lf 48934106603545) (lf 48934106603545)) (lf 3457357)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1103490770692259866) (lf 175926222913568) (lf 175926222913568)) (lf 123710025212121) (lf 810733704162213916)) (node (node (lf 1008911880453079196) (lf 1785940) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 999900281473581064) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857051963562) (lf 139651399606344)))) (node (node (node (node (lf 548875) (lf 9060679766) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 17047486560) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614661) (lf 828747003226963980) (lf 114912455614661) (lf 114912455614661)) (lf 7584210993)) (node (node (lf 112710479126669) (lf 139651399090200) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 8486511192379956658252) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 8191102048734865047574) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 46732801122309) (lf 1144026466007744540) (lf 46732801122309) (lf 46732801122309)) (node (lf 170427993604118) (lf 1144046261780742240) (lf 170427993604118) (lf 170427993604118)) (node (lf 1777864) (lf 936857586492899398) (lf 1777864) (lf 1777864)) (lf 3490145)) (node (node (lf 8117414157133615939732) (lf 1035926877187522612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 118760544075846) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 98965375320116))) (node (node (node (lf 1597587) (lf 131950456012912) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 105561170018368) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486230763019452426) (lf 6051207677487115059220) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1859763)) (node (node (lf 1433739) (lf 125351037157400) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 17046356052) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 7305631313796454940698) (lf 123709085524113) (lf 123709085524113)) (lf 3277089)) (node (node (lf 100065692762246) (lf 1144039660147474460) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565532897460) (lf 134702523547656) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 8191327255104513048646) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 6124994647185017716744) (lf 125907571876035) (lf 125907571876035)) (lf 131407143526599) (lf 1106004))) (node (node (node (lf 11074183301) (lf 1026915279751708696) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 1144046259633258560) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301387) (lf 828755799856988180) (lf 121510062301387) (lf 121510062301387)) (lf 140204310257855)) (node (node (lf 5436219409) (lf 1080990361923141656) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 131949449314388) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522401300) (lf 891813892027105312) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522871)) (node (node (lf 1269787) (lf 1035922479141011500) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 108861583835156) (lf 140200551833775) (lf 140200551833775)) (lf 1144037465621479582) (lf 105562176487448)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687948871) (lf 828753600028393480) (lf 56630687948871) (lf 56630687948871)) (lf 8121098341) (lf 105562176946240))) (node (node (node (lf 13490004101) (lf 688152) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 1144037464076976200) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7969885233938512265236) (lf 6375989319) (lf 6375989319)) (lf 3547567)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 131949449314390) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882121) (lf 7674737338654227218470) (lf 66526426882121) (lf 66526426882121)) (lf 3293521)) (node (node (lf 18143888187405) (lf 7379562419573154644020) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 108862389141536) (lf 106115691389105) (lf 106115691389105)) (lf 123710025113761) (lf 85771235786780)) (node (node (lf 2617548835) (lf 16107044948) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 7969876220142187741192) (lf 4899528773) (lf 4899528773)) (lf 16175194319) (lf 1026932874287022156)))) (node (node (node (node (lf 1106053) (lf 1035951068658057312) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 17047519332) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 7305631306099873546252) (lf 114912455614601) (lf 114912455614601)) (lf 16175186128)) (node (node (lf 6346382602072256233604) (lf 112158239719448) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8855464088253328293964) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 936849887629803542) (lf 114912858317001) (lf 114912858317001)) (lf 3408153)) (node (node (lf 85771907383428) (lf 85769960718364) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 1144040764490956900) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 999917876880851032) (lf 121510733373595) (lf 121510733373595)) (lf 3285391)) (node (node (lf 1302559) (lf 8412724202890844700724) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 7305541231908302716936) (lf 14161600707) (lf 14161600707)) (lf 6778560549) (lf 139650056749063))) (node (node (node (lf 1409359877) (lf 17046790264) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 139652608032832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 7969669061156398088212) (lf 14698520779) (lf 14698520779)) (lf 2007221)) (node (node (lf 1433759) (lf 17046355992) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 17047437396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 8191102050933888303130) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3309863)) (node (node (lf 13745439023113) (lf 139648446693404) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 108860778528776) (lf 12685058221) (lf 12685058221)) (lf 53332690001951) (lf 9059893259)) (node (node (lf 14966579355) (lf 8855464076158700388406) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 7305586267904576503816) (lf 125907571875973) (lf 125907571875973)) (lf 135805189808295) (lf 1785991))) (node (node (node (lf 73735) (lf 900818886352863256) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 1008916274136907848) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301381) (lf 855785094202769428) (lf 121510062301381) (lf 121510062301381)) (lf 140204243140798)) (node (node (lf 14026940557) (lf 139654083772440) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 14630715478) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 7674728328156437577760) (lf 52232641372183) (lf 52232641372183)) (lf 3506497)) (node (node (lf 120407194837147) (lf 1144040760732860460) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287656606) (lf 1103473178237517846) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1843297) (lf 9060401176)) (node (node (lf 123705863954589) (lf 13422755912) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 7969759126551875895304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1621361844068057160) (lf 109960223178824))) (node (node (node (lf 221195) (lf 15301640216) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 1144039663100264520) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 7305604289999667413014) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 125358956281956) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 972878685991010346) (lf 66526963769429) (lf 66526963769429)) (lf 3473749)) (node (node (lf 88521223397525) (lf 8486403092794760036404) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171361) (lf 1103473179177041956) (lf 106115557171361) (lf 106115557171361)) (lf 123709622460577) (lf 85770967646236)) (node (node (lf 12013838499) (lf 15301640278) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 8191246156226359771144) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735759) (lf 139651667558411)))) (node (node (node (node (lf 1597573) (lf 1080989263955099748) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 16107110512) (lf 15369281669) (lf 15369281669)) (node (lf 972891882211819716) (lf 8191102043237306908684) (lf 972891882211819716) (lf 972891882211819716)) (lf 16174940336)) (node (node (lf 7527046286980775231620) (lf 123151745450008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 1144040762880344140) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 7305793441184017317910) (lf 132505178595529) (lf 132505178595529)) (lf 3195163)) (node (node (lf 98966516703364) (lf 139648446414876) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651925142) (lf 139653412749414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 7674737355146901635140) (lf 999920078253867210) (lf 999920078253867210)) (lf 3252619)) (node (node (lf 6375612447) (lf 8486529193584326639668) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 134155788370084) (lf 100064618512438))) (node (node (node (lf 2483200005) (lf 900805692213133336) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1144037463540105280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 6125039689778361270292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139654554501302)) (node (node (lf 1187857) (lf 1035951066443415576) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 123153356161108) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 7305793443383040573466) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3211569)) (node (node (lf 48929945346057) (lf 109962706092076) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 81373255860236) (lf 1564735) (lf 1564735)) (lf 140202833862875) (lf 85770966892568)) (node (node (lf 8191210140627843104918) (lf 125357211287616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026930679425286276) (lf 7305604282303086018568) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1108012517094375590) (lf 15301959780))) (node (node (node (lf 1122439) (lf 98964099989528) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 109959216529480) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989769868) (lf 972878684514615316) (lf 990906280989769868) (lf 990906280989769868)) (lf 3187075)) (node (node (lf 11879587985) (lf 774704905868115996) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 139653009899606) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 8191246169420499304480) (lf 1777753) (lf 1777753)) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 112162266251316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1103486372377247766) (lf 1581121) (lf 1581121)) (lf 1585320401457315920) (lf 131950455947288)) (node (node (lf 123708011454621) (lf 131955086458956) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 891813890416492552) (lf 927851487757353094) (lf 927851487757353094)) (lf 15973761226) (lf 1035937874518523976))) (node (node (node (lf 1269899) (lf 1026926274868150296) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 1080973869785677896) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 7969714098252183502870) (lf 14966972619) (lf 14966972619)) (lf 3244301)) (node (node (lf 1220629) (lf 8412580074508629049372) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 131956026048624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 7305766433879904206896) (lf 66526426865689) (lf 66526426865689)) (lf 3408215)) (node (node (lf 88521223348365) (lf 8855355988668131672116) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 12349472816) (lf 869299194305118368) (lf 869299194305118368)) (lf 1013431976446263456) (lf 94567060668460)) (node (node (lf 15235113123) (lf 2080854) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 8191327221019652587528) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 125353386082388))))) (node (node (node (node (node (lf 286725) (lf 14630838358) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 2080986) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 7674512144379207122956) (lf 48933703852041) (lf 48933703852041)) (lf 9372026984762097385646)) (node (node (lf 81000833945388945089052676) (lf 1008916274136809496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 1080976068271849548) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 7305658333195195957270) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 46730922074117) (lf 1144024266984456220) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307581975) (lf 1035951067651424352) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034163400) (lf 972881985465417790) (lf 15034163400) (lf 15034163400)) (lf 3342687)) (node (node (lf 121506572181645) (lf 98964100251700) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1103490773510832196) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 900818890580885556))) (node (node (node (lf 1335435) (lf 126452897874022) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8486421113790339317824) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 7674737324360576057356) (lf 972891882211803272) (lf 972891882211803272)) (lf 2023635)) (node (node (lf 1433745) (lf 17046339608) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 126450683002964) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8191246163922941165590) (lf 123709085556881) (lf 123709085556881)) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 1144037461124186140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 87970057289736) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 7969903275824812474438) (lf 15101305051) (lf 15101305051)) (lf 3473785)) (node (node (lf 6375858207) (lf 1144040761269731380) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 7969660047360073564168) (lf 55531042054213) (lf 55531042054213)) (lf 7449927719) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 139648445939736) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1035933475465379904) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 7305658332095684329492) (lf 44535388872717) (lf 44535388872717)) (lf 16376365244)) (node (node (lf 3288473609) (lf 1080989262411497496) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 1080990361923141716) (lf 11879686289) (lf 11879686289)) (node (lf 186922882998292) (lf 7305658338692754096160) (lf 186922882998292) (lf 186922882998292)) (lf 3506485)) (node (node (lf 10330573015638421454868) (lf 864785694508711980) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200686117047) (lf 1103469879568367636) (lf 140200686117047) (lf 140200686117047)) (lf 140202699612319) (lf 100064618266648)) (node (node (lf 53330676293661) (lf 13422461000) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 7969714090555602108424) (lf 47834058006599) (lf 47834058006599)) (lf 8121098343) (lf 1138808))) (node (node (node (lf 79791760533807327459983364) (lf 100063611633688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 109959216545864) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 7674728321559367811092) (lf 7449747535) (lf 7449747535)) (lf 3318163)) (node (node (lf 1812127763) (lf 8855247889082935050268) (lf 1812127763) (lf 1812127763)) (node (lf 20669964324) (lf 1080990361923141718) (lf 20669964324) (lf 20669964324)) (node (lf 53332287348809) (lf 7969885242734605287460) (lf 53332287348809) (lf 53332287348809)) (lf 3178833)) (node (node (lf 18143888236565) (lf 131953475846196) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 1103473178908606496) (lf 106115691421881) (lf 106115691421881)) (lf 123710025212113) (lf 819740903148535836)) (node (node (lf 8265006124671624773776) (lf 15033172052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 7969849198544423469064) (lf 1646665) (lf 1646665)) (lf 13503521126143398363182) (lf 139651399090187)))) (node (node (node (node (lf 286739) (lf 9329115222) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 7305604284502109274124) (lf 119310502125765) (lf 119310502125765)) (lf 7583965233)) (node (node (lf 112710479093893) (lf 1026932871938015256) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 8855446073854818779212) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 7969786155846221561878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277079)) (node (node (lf 99516339626131) (lf 1026906483659014172) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 139653010096224) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034163400) (lf 972886383511928902) (lf 15034163400) (lf 15034163400)) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 1080962874132316212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 118760812511306) (lf 14161584323) (lf 14161584323)) (lf 1859779) (lf 98965106901044))) (node (node (node (lf 1597603) (lf 131950724448368) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 139650862317632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893214411) (lf 6124994653782087483412) (lf 13893214411) (lf 13893214411)) (lf 1728691)) (node (node (lf 1302663) (lf 126450683002904) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 125358956118100) (lf 16040583343) (lf 16040583343)) (node (lf 132505178546321) (lf 7969714100451206758426) (lf 132505178546321) (lf 132505178546321)) (lf 3195173)) (node (node (lf 100066162565254) (lf 8855473069064303984668) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559221) (lf 1103486371437723656) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 8781623065464292442182) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 14966595743) (lf 131953610063926) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 6272568599774962565128) (lf 125907840311491) (lf 125907840311491)) (lf 131407143526567) (lf 1138772))) (node (node (node (lf 13221666949) (lf 94566053412888) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 8486421118188385828936) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 7969759133148945661972) (lf 114912724082829) (lf 114912724082829)) (lf 140203773386943)) (node (node (lf 9731940489) (lf 126451891093528) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 139654083772500) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 972878685319921696) (lf 52232775721031) (lf 52232775721031)) (lf 3309887)) (node (node (lf 10404098780955983101962) (lf 8486511174787770613804) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 118757188632596) (lf 140200551833759) (lf 140200551833759)) (lf 9371954918371161129118) (lf 109960223064088)) (node (node (lf 87046200935750735069642768) (lf 125357748158536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 7305658325498614562824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584129097) (lf 139650862735424))) (node (node (node (lf 13490069641) (lf 704536) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 8486529204579442917448) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8191246162823429537812) (lf 7449731143) (lf 7449731143)) (lf 3178761)) (node (node (lf 14161191059) (lf 10469670940) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 139654083772502) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 7969885243834116915238) (lf 48934106505241) (lf 48934106505241)) (lf 3342673)) (node (node (lf 1279039888305635340) (lf 8486367063997741006900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 1103500666699710496) (lf 106115691389089) (lf 106115691389089)) (lf 123709890961617) (lf 85770967367708)) (node (node (lf 2886000675) (lf 983124) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (lf 16175194287) (lf 1026932874555457612)))) (node (node (node (node (lf 1138821) (lf 1080987063388209163) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 131956831289446) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013061) (lf 7969714092754625363980) (lf 119311039013061) (lf 119311039013061)) (lf 16175186096)) (node (node (lf 7526974222789667537028) (lf 139651667558424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1026932873280389196) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 972878684648833046) (lf 123709085573325) (lf 123709085573325)) (lf 3490073)) (node (node (lf 98966516703378) (lf 139648446398492) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802505322647) (lf 1080989262948466788) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 1071975470918910040) (lf 122610245066955) (lf 122610245066955)) (lf 3309935)) (node (node (lf 2214846491) (lf 8486511179185817124916) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 7969624018563054534664) (lf 15235342531) (lf 15235342531)) (lf 195719848296484) (lf 139650057429044))) (node (node (node (lf 2483101701) (lf 774704900767711256) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 8412724209487914467392) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 8191029990041315360788) (lf 13893198019) (lf 13893198019)) (lf 17114783975)) (node (node (lf 1695903) (lf 125358956118040) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1026943867054456916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855378520966094717072) (lf 7305676349792728727578) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3162411)) (node (node (lf 48929945346069) (lf 810742496564248620) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 1103500665089097736) (lf 12685058205) (lf 12685058205)) (lf 1576312652513787934) (lf 1105931)) (node (node (lf 12819095703) (lf 8855473083357955145782) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 7969669054559328321544) (lf 125907840311429) (lf 125907840311429)) (lf 1108016365720846534) (lf 1785995))) (node (node (node (lf 188423) (lf 1026919677798285336) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 1026930672914825288) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724033677) (lf 882806691967041556) (lf 114912724033677) (lf 114912724033677)) (lf 140203706269886)) (node (node (lf 10805715081) (lf 6641602571436743295004) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607889) (lf 17047437398) (lf 132504104607889) (lf 132504104607889)) (node (lf 1540282755513507910) (lf 7969876233336327274528) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3522881)) (node (node (lf 120407060603027) (lf 1144046258291081260) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287591070) (lf 91269531746326) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 53332690018337) (lf 123154362794008)) (node (node (lf 123708011454623) (lf 17047289928) (lf 123708011454623) (lf 123708011454623)) (node (lf 113812943986883) (lf 7305703361494888349704) (lf 113812943986883) (lf 113812943986883)) (lf 16040878283) (lf 119860190306376))) (node (node (node (lf 352267) (lf 16107044888) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8855473093253559795784) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 6125039690877872898070) (lf 14966989007) (lf 14966989007)) (lf 3326217)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 139653279334500) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 7674737340853250474026) (lf 53332287332377) (lf 53332287332377)) (lf 3490133)) (node (node (lf 103914654638235) (lf 8855337974269622157364) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 12349374500) (lf 106115557105825) (lf 106115557105825)) (lf 1013431976714764496) (lf 11543863340)) (node (node (lf 15235063971) (lf 15435874390) (lf 15235063971) (lf 15235063971)) (node (lf 5973286983) (lf 7969903241739952013320) (lf 5973286983) (lf 5973286983)) (lf 140203907735727) (lf 9060401236)))) (node (node (node (node (lf 1204359) (lf 125353386246244) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 17047617648) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 7969759128750899150860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023669)) (node (node (lf 81605370723245044590002182) (lf 125351037141016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1080976068808933452) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 7674728322658879438870) (lf 123709085556937) (lf 123709085556937)) (lf 3244315)) (node (node (lf 1237015) (lf 8412724189696705167388) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 139654083838064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 7969885260326791331908) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375481)) (node (node (lf 2080595991) (lf 8855464075059188760628) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 828743704423596040) (lf 1613893) (lf 1613893)) (lf 1099004218327990436) (lf 100064618528822))) (node (node (node (lf 9463472261) (lf 1026906483658555416) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 8486529200181396406336) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 828750302298767380) (lf 1679437) (lf 1679437)) (lf 25233924184)) (node (node (lf 1140957193) (lf 1080987063388209176) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1035953265466703956) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 7453376403172240179226) (lf 14698569923) (lf 14698569923)) (lf 3375413)) (node (node (lf 18143619751945) (lf 125355869110316) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211743) (lf 90169349013516) (lf 35738356211743) (lf 35738356211743)) (lf 123710025195679) (lf 85771235328024)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 7969687068957837836296) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108016365720617126) (lf 15435874315))) (node (node (node (lf 1237127) (lf 139650056749080) (lf 1237127) (lf 1237127)) (node (lf 1342097980609806346) (lf 139651399188552) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990904631520952460) (lf 999900282278887444) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195139)) (node (node (lf 14027071633) (lf 1144008873821437980) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1035953265466703958) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 7969759141945038684196) (lf 53332287348821) (lf 53332287348821)) (lf 3227975)) (node (node (lf 981871590655615114) (lf 12080283700) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356162593) (lf 1103490770423824406) (lf 35738356162593) (lf 35738356162593)) (lf 1585320401457315872) (lf 9060679704)) (node (node (lf 123708011454609) (lf 13691191372) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 909828288926007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15973761194) (lf 1080973870792310856))) (node (node (node (lf 1400971) (lf 1080969471201902616) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1080976068271833164) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 8191075027137100775446) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 46730922074131) (lf 8486367050803601473564) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 139654084640880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 7674737344151785357360) (lf 66526963769417) (lf 66526963769417)) (lf 3490135)) (node (node (lf 103914654638229) (lf 1144026467618357300) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305052832) (lf 118759067680816) (lf 869299194305052832) (lf 869299194305052832)) (lf 1013430876934635680) (lf 819754097288069172)) (node (node (lf 1351717) (lf 15302606948) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 8781623031379431981064) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 126452897726548))))) (node (node (node (node (node (lf 548869) (lf 123154362794070) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 125359358771296) (lf 12148056227) (lf 12148056227)) (node (lf 5436416009) (lf 7969660049559096819724) (lf 5436416009) (lf 5436416009)) (lf 1974385)) (node (node (lf 95117487743109) (lf 1035937872303685656) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 112158239801420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 7674593214670058078230) (lf 53331750395977) (lf 53331750395977)) (lf 3162391)) (node (node (lf 46732801155093) (lf 8486421093999130017820) (lf 46732801155093) (lf 46732801155093)) (node (lf 170428463505446) (lf 1144040764222521440) (lf 170428463505446) (lf 170428463505446)) (node (lf 15034163400) (lf 891820490707484740) (lf 15034163400) (lf 15034163400)) (lf 3408225)) (node (node (lf 6936696433977169445004) (lf 139650057011252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 108864805060676) (lf 5033746499) (lf 5033746499)) (lf 1892579) (lf 918833289358835764))) (node (node (node (lf 1597579) (lf 126453166309478) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 918839885153534016) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 7969885229540465754124) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 1695889) (lf 14630436888) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 131948912230484) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579089) (lf 8191327228716233981974) (lf 132505178579089) (lf 132505178579089)) (lf 3211553)) (node (node (lf 100615985488019) (lf 8486529180390187106332) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 1103473177297993736) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 7969930297422576746566) (lf 14832853197) (lf 14832853197)) (lf 3506553)) (node (node (lf 10805829787) (lf 1144046258827952180) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 8191020976244990836744) (lf 55531042086981) (lf 55531042086981)) (lf 6912794663) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 810742494416699416) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 1144040762075037760) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104516) (lf 7969741118750436147220) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 140204310388959)) (node (node (lf 5435957257) (lf 125352379449368) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 126451891093588) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522401300) (lf 7969741125347505913888) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522869)) (node (node (lf 10330573015638421454856) (lf 8486403088396713525292) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 140200686117039) (lf 87970862596116) (lf 140200686117039) (lf 140200686117039)) (lf 1144037465621479630) (lf 1105944)) (node (node (lf 35736342700049) (lf 13422477384) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630687899719) (lf 8191075019440519381000) (lf 56630687899719) (lf 56630687899719)) (lf 7584145481) (lf 2080903))) (node (node (node (lf 9740205138888510980100) (lf 13422362648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 139651399204936) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7969876226739257507860) (lf 5302214727) (lf 5302214727)) (lf 3482023)) (node (node (lf 10134659219) (lf 810733702887145500) (lf 10134659219) (lf 10134659219)) (node (lf 20669964308) (lf 126451891093590) (lf 20669964308) (lf 20669964308)) (node (lf 66526963769431) (lf 8191246171619522560036) (lf 66526963769431) (lf 66526963769431)) (lf 3244369)) (node (node (lf 18143888236557) (lf 12080578612) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 12349341728) (lf 106115691421873) (lf 106115691421873)) (lf 123710025179345) (lf 10470121500)) (node (node (lf 1008911880453079184) (lf 15301640276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (lf 16175194343) (lf 112159246417996)))) (node (node (node (node (lf 548899) (lf 17046757462) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514274869385) (lf 7969687071156861091852) (lf 110514274869385) (lf 110514274869385)) (lf 1657386792661942320)) (node (node (lf 112711552835717) (lf 1035940071326973976) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1144037464345411660) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 882806692101259286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463)) (node (node (lf 99516339626117) (lf 1035913683047972892) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091735) (lf 8855473108646722584676) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163400) (lf 999907981276201030) (lf 15034163400) (lf 15034163400)) (lf 3457381)) (node (node (lf 8117414155484147122316) (lf 1026940573888315444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 118761215164496) (lf 15235326147) (lf 15235326147)) (lf 1859747) (lf 1035926879402246196))) (node (node (node (lf 7158066364012550996100) (lf 139654083960944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1035933474257289280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 828744804740546580) (lf 120410282221763) (lf 120410282221763)) (lf 1108019663920054450)) (node (node (lf 1433735) (lf 131948912230424) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 131956025983060) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 7305649328194964455450) (lf 132506252353681) (lf 132506252353681)) (lf 3162407)) (node (node (lf 819742003734659206) (lf 1144040759659118620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 1103489669972656136) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8781623070961850581072) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 10671579287) (lf 17047142454) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 828744803935240200) (lf 125907840344261) (lf 125907840344261)) (lf 135805726941383) (lf 1106006))) (node (node (node (lf 13221798021) (lf 139649519812632) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 918844283200045128) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121509793849541) (lf 828759098391920660) (lf 121509793849541) (lf 121509793849541)) (lf 140204243271902)) (node (node (lf 10805715085) (lf 139653412601880) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 17046634580) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 999900283084193824) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 1270031589404983306) (lf 1144037462197927980) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 864796144030826654) (lf 1103469879702585366) (lf 864796144030826654) (lf 864796144030826654)) (lf 1144037465621381278) (lf 9060384792)) (node (node (lf 87046201075363972919820304) (lf 126457259802696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121000009) (lf 918844284206678088))) (node (node (node (lf 900799099506311300) (lf 1785880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8855464086054305038408) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7674755343157132083220) (lf 7449862223) (lf 7449862223)) (lf 3211529)) (node (node (lf 10403111059) (lf 14631010332) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1035953273251348580) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 8191246172719034187814) (lf 66526426882073) (lf 66526426882073)) (lf 3375445)) (node (node (lf 1279038238836817932) (lf 8855301945472603127860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691323553) (lf 118757993938976) (lf 106115691323553) (lf 106115691323553)) (lf 123709890961569) (lf 1035913685262712860)) (node (node (lf 11208532131) (lf 2080852) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 7674737322161552801800) (lf 48933703852103) (lf 48933703852103)) (lf 140203907735783) (lf 112159246712908)))) (node (node (node (node (lf 1204357) (lf 123154362990688) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 15436021862) (lf 12148056197) (lf 12148056197)) (node (lf 114912455598217) (lf 7969732107153134878732) (lf 114912455598217) (lf 114912455598217)) (lf 132507124760752)) (node (node (lf 7527046280383705464964) (lf 5772050456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8855473095452583051340) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 999900282413105174) (lf 132505178595533) (lf 132505178595533)) (lf 3522841)) (node (node (lf 98966046916740) (lf 1080949679992782876) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 139653278531684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 7674737351848366751806) (lf 122610245001371) (lf 122610245001371)) (lf 3457393)) (node (node (lf 2214846487) (lf 8855446060660679245876) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (lf 125909316706469) (lf 139650056749067))) (node (node (node (lf 4630585349) (lf 810733698323546136) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 8486511185782886891584) (lf 15503581351) (lf 15503581351)) (node (lf 14698537163) (lf 828747003763834900) (lf 14698537163) (lf 14698537163)) (lf 17114783927)) (node (node (lf 1695919) (lf 17047437336) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 1035951066443415636) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906966672) (lf 891813891624452122) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3244331)) (node (node (lf 18143619768329) (lf 1144013272941756460) (lf 18143619768329) (lf 18143619768329)) (node (lf 12684992669) (lf 118756383326216) (lf 12684992669) (lf 12684992669)) (lf 12913153249393488019486) (lf 9060384779)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878649893058) (lf 8191029983444245594120) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1108016365720846502) (lf 15033491552))) (node (node (node (lf 319495) (lf 1035926877187244056) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 1035937872303784008) (lf 101166882275464) (lf 101166882275464)) (node (lf 121509793800333) (lf 891813891221798932) (lf 121509793800333) (lf 121509793800333)) (lf 1148553160883421374)) (node (node (lf 11879456905) (lf 774704903452196892) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1080987063388209238) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1540282755513507862) (lf 8191237162221244547104) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3547567)) (node (node (lf 120407194820755) (lf 8855256909476329340980) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588483047582) (lf 134702523662358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 53332689952801) (lf 125353386082328)) (node (node (lf 106113677893777) (lf 125358016593996) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 7969786148149640167432) (lf 127007083520195) (lf 127007083520195)) (lf 16040878251) (lf 1008916276754251848))) (node (node (node (lf 614411) (lf 983064) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 1035937873511891016) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 828750302432985110) (lf 16040730831) (lf 16040730831)) (lf 3178765)) (node (node (lf 14161240211) (lf 10469965852) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1080990369036763238) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 7969885246033140170794) (lf 66526426865737) (lf 66526426865737)) (lf 3539285)) (node (node (lf 86322065875085) (lf 1144024268595068980) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 12349390886) (lf 106115288670369) (lf 106115288670369)) (lf 1013431976714764448) (lf 94567060389932)) (node (node (lf 11476983971) (lf 16107044950) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 7969930263337716285448) (lf 48933166964745) (lf 48933166964745)) (lf 17114718439) (lf 14630838356)))) (node (node (node (node (lf 1335431) (lf 125353654681700) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 2080888) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 7969786150348663422988) (lf 936859236700815496) (lf 936859236700815496)) (lf 2007267)) (node (node (lf 1187979) (lf 126450682986520) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 14630436948) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579145) (lf 8191237156723686408214) (lf 132505178579145) (lf 132505178579145)) (lf 3277083)) (node (node (lf 47830433718291) (lf 8486511165991677591580) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 1103463281693196296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 8191246189211708604484) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408249)) (node (node (lf 4228112411) (lf 1144039661758087220) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 7231790284410349322248) (lf 46734412128323) (lf 46734412128323)) (lf 134155788124324) (lf 1026920779659116598))) (node (node (node (lf 10000343173) (lf 1035913683047514136) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 8855464081656258527296) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 7305631310497920057364) (lf 44535388921925) (lf 44535388921925)) (lf 2007261)) (node (node (lf 2214731789) (lf 123153356161048) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1080989262411497556) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 7674737332057157451802) (lf 14698569875) (lf 14698569875)) (lf 3391797)) (node (node (lf 48930482233365) (lf 11543707692) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179319744348190) (lf 12349177868) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 140202833862863) (lf 94567060045848)) (node (node (lf 35736342749209) (lf 131954281152576) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878649892996) (lf 6125039683181291503624) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584145509) (lf 16107044871))) (node (node (node (lf 1368199) (lf 1026920777309929496) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1008916274136924232) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989720716) (lf 7969849205141493235732) (lf 990906280989720716) (lf 990906280989720716)) (lf 3227907)) (node (node (lf 14027202705) (lf 98966515908636) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1080989262411497558) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 7969786163542802956324) (lf 48934106603593) (lf 48934106603593)) (lf 3293511)) (node (node (lf 981870491076804746) (lf 14631206964) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028272) (lf 1103492969447112726) (lf 175926223028272) (lf 175926223028272)) (lf 12986944728738332016672) (lf 17046757400)) (node (node (lf 864779649745649808) (lf 17047322700) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 936849886690279432) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15973564586) (lf 109960223457352))) (node (node (node (lf 1663115) (lf 139650862153752) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 112158239785036) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 6125057705276382412822) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 29139004497941) (lf 8855301932278463594524) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 8855464099248444571744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287234073) (lf 7969885249331675054128) (lf 53332287234073) (lf 53332287234073)) (lf 3539287)) (node (node (lf 121506840682645) (lf 1026919677798547508) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194036617376) (lf 12752191550) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504023779) (lf 12080701492)) (node (node (lf 29140078338083) (lf 15436824678) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 828743704692031500) (lf 48933166948361) (lf 48933166948361)) (lf 17114718383) (lf 131950455947348))))))
set_option maxRecDepth 524288 in
private def p20406 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c2f043cd87060f326e1c5eb0171370623f83e29aaf0ab46ab4d8b8b021782119cd8b046536fe2c385ba9b73364c0e6447388e636e26dec303069d36ee23983da9b730e241ed4db787120ee2359c6870d6536d615686049b670434103802e9b0f17842c0858f04451b961c483e284b71b9412d46718ce2019a6a8c47307c51cbe254861a8e5b127c30d472b808e033c13f871b8302024a1abc64d055a0d5a38cc02901e20bec1114715875e34ec2cc47138ce2018a159c26b051601d4041800505651c4629581e48e1f0e3c1c6862e8e1b0374259469987ca143218fc66d0d32053218bc3170c4e0c7a092c1251b160f3a159c28b0565020e03880828d0b015c3424661851a198232dc0590cb51b5e0cb8d8687a711a41e9400d832e00321e8c04b1aa1019e029806680c7014c031406580a60192116c05704590536039814c829f01cc0a743cf80b20f3a1e6c059079908ce02c83d08463015c118412580ae08ca02ac0550249048e02a8122885301dc214408580e20212223c489088d097603a825c885701dc21546a38e5e1a8a32fc71b0cbd1a1e39586868cb31cac32c46d58dae1b52363c6d70d8d1a5e36b86968e171c3438546fd8e1a1bf237ac70d0de91b8e38c86e28e0b1c6438746cf8d9e1c42381c6cf0e091bb636786ec8d5b1c0c38a46ab8e261aaa32ec72d0cb9198e39686ac8023198c008465f8cbe004232ec65d0021196632c80108e47030c02987228dbb015c36e4d6980fa35a213bc07d04ed10ee03f843a813701e404d409780f2025a2cdc6310b350bf631982fc85ff18cc17f423b80be08ea132c07d04c907de03e81f687bb01841ee412f80ba04ba037c05b00dd025603c8094812701e4049409980f20262094c05d0251166631885988b3f18c42cf459d8c62167217dc63305f50c06319830085f318cc17c415b80f6056a0acc07b02b1057e03d815e87bf01841ef43e180c20f826aec3911ab934c602f8d308e471c8c0314db18b1a00ba35cc0e7025701740954189818a1ae2096c05d0259061e0c48643030d36be02e81a902590ace159825c87c701841f14dad9abe153a6d5c5e90ca936a632183789b4f189432946998e561a62117c057045d369606f8da388ea02e26d0c2bd017135f615f80b88dc31b6433646dd852235f236dc6db0d031cb4370467d80fa0a6c05c409d80a6027433e872b0cda019c0028684859b0b3405c4007813a19f4340872b0e3619b436e80070799367e02f829d0171001e00380669b070c1400146e58ce21ada330c0c508d6169c33046b38dca123a347c09d0cfa1cac33680668cc30fe402986608d0f19f404e46858d0a08ba339c053006a018a006c13701860a34001c05300061c0c359822d001a0014343400380a619cc34780028d9b004404e8d830cb91a8636687030d4119fe33f809c9b3b0a843094d638da20d8a391cd930395096e03a825a8d7701e4068827d0d751b4637886d08cd319a437a472189761572378c7230e411ad639786f085671ad46b182b29b3708f418c4d998946185a6cbc47701713656241854c8ccb033433246b18e361ac26c9c6a90ce31c6c33846b980ae1ae26c8c0dd0ae6079a6c4c0b506b11a3601f868c8d7300cc03146798e5a19e215ac6b905691aee02380928d5f015c35d466580f200f4049465b8d5e1acc32d86650cda1b7c6c44d8f8d020272330c09d0cfa1a0432d86610cda1b746c4cd8900cd363638d86dc9b171acc38186de8d7707b411743d3870e134c1e9400380c6000c091408381060acc33c872d0d751a2e03f8471017107d60fa809c8d071c6c34541f58d0607d40914d89800e0f3a6c3c055006a030c09b871780c6027438b866c8d3f1c4c34f4d819b021aba6c2c72b0d5d1a6e396869a8db31cac36c4d838e5a19fa0aec07b02b91a1e09180630d0e3606395866c9aff199435946858d66027433286849afb07b411646b9813a1ae438bc72b0cf9199e052835886a7199c38b416180f605821a8c35301660d42365c5ef0ca119ae33586ca8cd319a43934d7b8386157235fc72f0d7d1cc631982d905f51b2639886c89af304841844d77894e185a6bac0dd07011a5633486949ae71bbc37cc7310df11b0635287230d8135c616a82c1017135be2748d6d8242135a69dc61f1a7535ae19886449ad30a941324d498a4e10cc22c47098ab612ee39087230e1112c625880a709752a7626f84c29533005c01583b884ef07c413b8264952f0e446a44a938c660ca419682f895232a4454985bf0b962a62549ca9d0b822a5a548ca95152617145484d6793ae27742e589da9acb35945fb83f117e1359620183f517dd358e39586b89ac30cbc3224d5f814e02d40f043db80c20f6a346c05b01aa01ba0fac7130d1907ce0f981f50c5d3576030847907b5356e17a81109ab3184c30d82a11aaf120c05c44c181da13026aac52b08b5354e0d685489aa30bd408d47018e561c026a7c0e7022507a6295845e83c707a405181e29a9b036c16b4d4b854218126a4c07f08f210ea6a3c5710c8935162b286448a9718cc10c859e8a8f152c05a8546841f0884107802e9a87140431e4d418a5e34fe19b86449a7b188469dc3311a7314bc32241f783ee099269bc52b0c8934d624c84ab017134ce277863c95af34cc55c84e115ad34ce27384f3154d34c60fb82a30475) (ReplayFast.packedGroup 6 0x18d47504ec58ef61e44100881c9d871c7c35f82e49d8302b405081e71d653afe030805b07e22f6a370c06100b60fc45d04005801e00143704eb380ba016c7594ebd820e132a75dc06100ba0fcc651813719b13ae6030805b084500de1c180368faf1f5c26e84f10fa51f5e3eb84df100d16a6030805b17fa16a45f84cc780be017402d8bcf191204dc66344ff9d723aec40384ff0fa53aee27484ed0fad3ae63aa874d09ca1d4a5dbc06100ba016c5fd8bb709a22fca75bcbe102722eba759ceaf1d662e7402e805b1d6b04c45d74eb380ba3abc02d8bc09d6300740098113066a045a757ceaf026e04f46174eaf987a04cc63b4ead8266324a667c137199d3aae05680a11d53079c19881e0978f017402d8bb7178e04c45d34e2d866e38b2753c5a717413a960908ea398ea169c63c4ea180c2017c2f785bc9d0f0cd469c4e859d0a3a1a2afc70b0abd3a7e29486449997018402e805b19222f6c09b8cca9d3b15fc2dd4e2980be01741a283169ae71b9c6b98d6e8dcf041c714465b851a1b7a117c65b045d19c60f58297045d123624686710dcd3a6e24083dc9d33161c2f14e978bf2161c2da4e95871610ea0a6c0e302d20532749c6370ca13a461cc862e9d1f01341de417782ee046a746c1dd094a15e2745c0e902c13a266fb8e7a921b3a24745883d020e2432745c0ff02122272744c85511c204044bf4e878e761d3c08487409d0b3a143b081070ed13a1608080ff0f11218643085c110bd3a0e2f78e818c6a193a6a8c4211aa2109273fc4c71cfb1bdc36382e89cf714b42bc4e798c6e0d143294e77835638e2711c5811b16388c2ed4e7588661172739c57f0b31386e2cd8599009e386a738c58104be17726e2c33701220a121d9c3ab076600ba5bfc07f00fa37125bcc77500f201f4161821105051f1610883008eeb1f143ba87c10b961eec3e4c07f00fa362a097c7c90e9204bc055807d004a360411d8b7916ee2d6412e8b7e9b0318d42fb865096f736040334b3f9cb21f223bac2d10e921dd403c807d167e2dec1358b789cdf040473046cb8c6a1b2a736c33b0ca139ae19682f89cd301fc03d85290a3d1d8e29587628f5b01fc03e8d8b00f2009c00a87ac9ccf14bc22d4e65874e130a731c2d10c35396e2a48654986f179c30a4bff987a30dc0b38bfe8ea314943a847b989f61ec608387808f5b117422d849d07751e2e084878185ce1dae36387678e5218f23a4c7490f891d0e198807900f61d0a3a4c3290e921e043b5876701fe0b9c36286f50f5a39843d8476b8f021d2472d81db0f72350c38f86bf05ce041c3d6476380fe01e4251845a8ea301fc03d853b0a3d1d0e29681db03191cf639e87630e8604243a84763820203fc3c5473d8e7a1d8c083876a9cc3138c2624e5f8242138c08084d71ae6131272ec2e70d8e1bda72dc0790046005403d8117030d39561998e549caf0cbc03c807d1cad396603f807d1bad395e16182849cab08441434309861218f433587289c2b18cc70a412f804602a40974e538cd21312728c5e90c2d393e0b48c149c9b012404b41f983f207ec31746db9c3e0cdc04a442b8db610aa32cc0df096d015e02b81eb0cb12fe603b84690d0d15662aa855917f1392e0d881589c93036c723c1ab0171391606d8e43835a02e2720c48107c138fe14d82711c7b07c41324c0183560a7c1b7834e808301040374a758b9e172c53a4a6f8b8a17242e08a6e8fd734c412947cf98021f3c1d287ea98030e9c1d087d88883110421f8c009c77012c08b4dd58b6208ea6e9c19d1ba9374605e80311ba215ac25981631ba538e603e82a5017138de32e866e9c6b06bc077812e877f11e41df4e3383620a941a74e3181a2025a717c17f0c8938b62978091032138ae14f83589a97120c6a54e2989ba1312713c21105f1046e0748158822b046c00b81149c4b0ebc2cc4e23854e09da710c0d3096d0efe1c883dc876f0edc00d83be9c3f034c04b4e1d8092114470dc38b0771386616886149c2f0cb410c83009c2b0cb43224e13865a0bea708ce0b0989383e2c085da9c1b076c1bd4df38a4e37ca25dc561097618f2705c6f51c131c9c31e4e0785a20e02702c71f0c79380e2c28583005d3806273863c859b189428d42bb85760b326ffc5f50be602e46fb8dfd895e15e26fdc5f5017137e631e86d18da20d826fbc1d903a602e26fac4db0c7937ce219851a9b1f16042cd4d8d8bd2184a378c2c306f11a9637886a480e701cc038816d838a05b2378c6f10c7935fe23a84af01711b7e02b86df1b1a35fc6c78009045d37c62938520881b0e2420683da9bdf012404a4dd181ba3742370c3cf0dc2019a6d1c1ad01ba368a6f6c5870bb537ae2968190806f00dc1f683cf0dc201926f4c03d012903d607a81589b7f03a40d3817302b103de0ac815d01ee146a6d8c66d00cd1b766df86048d6f163c6d846b188ea153a2d7c02b01d603b41f185ab8b5616bc317425d83da0a4412e86b70d620c1436e4de7853e0b5a6f2c395072618ba6f1c33505f136066c0822e9bc30dd4322418183021912119c5f30c9d08c611982309bbf0b6417c4ddd86e219126edc5fd0c9d37662c085989baf17a42ef4dd581ca05326e9c43d010937462b581e49b9f06e41a74dcd833e05326e5c29f037236926abc1b91aad3726089811b01d60be26e3c6051b8b)) (q (ReplayFast.packedGroup 6 0xf4c0bf855906ae10146938cd91d76155c3aa440587ca018402e87d7080a328426787f482ff02b4050817f03c10f4e00e80130a5a044a0bec20307a60fe41e9806100ba05f4234c40919450dc62048cfe82fb07fc1b883d30aaa11a429880610ac604ec09b8c6b171233640be8d468ac70f4c0ff83710aaa11a42988563099e1d4a2b1c06118d62e242d4446987f2158c1f280b1014212cc21e84b90c0e018402f805d00a200740098c6b19fe328c67684e5018a068c146844908aa3494613807708d22fe401882b50cee021413781631ab633922b1c3e509fd155668383d380c2016c2b1837103fe0f942aa84ff07ca02c405084b300c2017c02e805b00a22f5c5f88bb5179e11ac0d183eb0b4e2fac224845517ea2e541e980c10cb515560ff805b0aca2cd429885550b5305f4322456583fe14c42aa817d07ca2fcc5ec864482fb05f42bb455580c2016c2aa446f8c8a0dcc2bb437180c2016c1b8846f0aab2e841fa8ba488df0dc41fc8061081231aa1f7c06107de11bc635840518d111be1fb83f318e10fbe030805b07de2e821b8c1ff06e2080c0308555195614c41f280b10142091c0be8577097212cc30883f900c2017c02e84e5089210246728cd9194633b46968d2508de0a5c36b45558a620f9405880a100c2017402d856502fa15dc25c86110b522fc45d98bc3099e155440345a980be01842dc805d00b60fd45da8bcf0b52134c404456580c2016c2b1cbdb07ea2f822acc06100b60fe46b244e58802102468e437187ca01843228bd9165e0fe45c483ff17090d5e298806100ba016c5e18bf10ab22ecc26788068407080c1fc84e48407018402d8d6483ff07fc1fc820284e707b434242038ac607fc03086e10d32158c0ff85bd015a018402f805d0aca15ac3bb8d0d194633b466c8b89018604dc0cb8645040633fc146800d1b060c0c68c836506ae18542dc8d2d0b4a182c411420380c20dc41238ce5006a018402f8ced015e0284031866d0cde3614331820305ae184469685a50ce1080e0f5826704e6080c67b85c305221aba3bbc40903fd1a9e05780ad06ca0d3a2dec061081234aa272c0610dc106860d08d8283ff158c030805b03fe35920bec01d00260bcc0be811088db0084009852b077107fe34c85631026018402e805b0ad607fc5ed8baf17c23b645e041ff8d3216f42b188130ad61594272806100ba016c5f781ff07ea2cc45d98bc319a204e45c9805b00c22cc46a282f30ad62f0c00e801308da2eec0bc811088db02fc02d806100ba2ecc0cb8167039a1a9c34d8dd283ff016c2b280a107ca02c425a8b3519a22e542b28cd305e600740098bed00be016c5e7806117e2169c2b58bc5017e01c402e8bb5032e1ddc5ea86110b722ff412387790f1e0a5c2368bc903fe1a123bbc05f00b62f3c0308bf1017e01c402e8bb5032e02bc00f828d0eee09ac1328bd28eef181c02887770569334e02d8b350c89334605080130db6191264fcbf1193b0fac5f54bf380c2016c5f3c3f507fa2f9a597c06100b62cd459883e9165d2fbe76e85bc97db0cdc0884bd580c2016c5ea83f517ad2f6601080130c620eea409c06100b62fec1fa8bf28ac71a642de83e500c2016c01080130ac6204c2b38bf307d62f645f648138ac616f45f788128ff700740098633022d1f9e75886448eef0f143bb47cf8f9e1f9c1d187fa97df0f9402d802100260fc41f58bd917d1204e2b185bd07ca018402d802100262fbc1fd8bd917cd158e20085bd0d321394409856318db00740098eb1022e2ede319864490270f94010801310262edc1f98bd91a4615cc66b4bb780c200840098bd91a3d204e409806100ba007400980c307f2343c6528197022e044c17a8163176e339a5eccedd07712ede6dc867290270f94010801d0026204c1dd83b9022e044c3188e869027018402e881307e6347c64d856919a1204e4098d23193a15a409b8cd29027159c2b98c9f026e335a34cc69910252e8e1f58bd890272e8c1fc84e5102e204c1f280b1015a0284030805b100e2edc2a78ea1097235925d1c4e518da121440b806100b61fe427b8699174531b6272881707ca1fe427b850507ca205c76b88138b92204a5d3c02100260ee25d1cbf10dc3101c2048d268b7b018402d86e1174216f42038c688b7b1b84272805b00c22e8463683e5016202b4050840918d6159c40b84b90b9216f440946e187f2016c5d383e50dc213fc77246e180b601745cb8ba317323b643708ba49db304e4769c4d10ea52e8e2b4856b07df2e941f78ba28dc3159c3708ba289cb0f9402d85531da6139476c8ee58a0a2e9276cc5531db13b8e17a8e3a9db33b4c76c4ee18afe166a76cc3e51db23b7e05880a109663b7600e8013022e044c76dc6331d0d3b66765805b0d3213945fb46d780ee1b5a769cecb1da60f9420483f90a1a3b5e05880ad014201846958d270b7a12e2769cecb07ca02c4050806107f210242008ed30a0a2e2468e8d2719b23b562598eab08a61912769c3e50a1e1024030805d194604dc3ae85c90eb13b4675586448b7b3a842a745b98b7a188c2dc4ecf815a02840f34d0780c232ae20483f91a19304e20083f91a0d30366068cab02d2304a606c16b02ca3032765c4071d95334609b8cd09d9b10cc2ed44e589fa13944054ecb87e23b2602d806116653b1e048845e9d43) (q (ReplayFast.packedGroup 6 0x12cc3538dea80c7016c7658bf680ab1ccc0cb805b166a03841f2805100aa07d406480bf17ee05fc5ca405580be016c5e7828d052e2f5c5fe82030c221d6c2e8875c8023000c2ac818300b62cd4042800302fa0f94031801106e60652008c05b000602b4050817d0306018c0f283e5016212cc1c281a1172a01c401c8b3500be2f3c07080af00a2007c3228175066e2ef4132819d029a2f4c34e869f03da1a0c00883c300a907fe1b185610e161b4a0d0c05b166a0f940bfc1811939018e070805b0aa615ac5fd81a308d6134c0bf80628307016c59a8085000605f41f280ad014204c45e2818317d60f9c5fb81a103ce077c2b58bfb09a61fd41d081070fd23a1c3c641a186e60ffc0cac0b1015a02842598d3903c10626312862d0641060e00183e502fa021402d8131178a156402d8b35015a02841f7818308da15ac6a38bfb08de134c0ef817506ad060e05880a11da902160be805b010a060c0c48133026a2f820c4c1830006017402d8baf07ee32520c1c17d01f60214759805b00060f9402e8189175e2d5c1f683f3191e060c756418982fa021409984ff00b602140be8133165603ec75983e50312060e05880a10ae63b52042c05b010a060c0c4cebf17bd060e02d808500062e8c0be805b00ba02145d7805f17962cac00183e500a206045c88195087a11242298bdd08ce0e1c0918bc103fe1a240c1819d177214dc3224183810a016c0be805d175e0f94001818301c20154268850517c1048e01c807101c2065c2aa80bf0cf619dc341865f0d0e089c091418383060214001805b03110656042800307ca02c4050805b0966060c0c4c5730ad62f845f184cd0ea5060e02d805d010a2ebc0018bc11db21d4c5f084d30ace2f8a0c0c0b10142004c22a84b30db611b4322408587f2000a031c1a309a60152001c0611d92000c60981811d9205f402e806100063244099819500660f9405880ad014200742038d0b0ae612cc21e8455184202f4031866f0cf202140b1816902b232da0c0cec900c232ac001c1951d9205f4030818100060dc400183e503062f640ca817d1d92062403083e501620284009827f0dc212cc36d8d46831306841f280610dc209e41f784090266031405880ad0142018402f805119da0fa4692828d03120db4336866f0cf2374413a8d2a87df00840098449077109e62048c2684eb068c5fc41a180c20174234400387ca060c5ec817d1d9206541f78181015e02b4030805f04ea04cc0d0836d1d9e15a42038ceb19fa34a414680c5034636f400141a184ea018402f840719d633f468b828d018a068213ac06100ba09d20c1c1951d9201841f2827909ca0fbc0c1440585620d8a1ffc1db06523a121f7c0b1015a02842b981e1096614bc76843e9818a018402f805d194633b468c828d0341060613c8180830710041f7418180c20f940108013030606041dc84e483030ddc767856f0301060e1bb8385015a02840c0864503be0cdc03086e106ee0e1405780a105ae19142518eaa830306041bb8061015e02b4050805d003e3b3c0ef85730c8a0cdc1328247080e32846718c2519ea04cc136873e83030ddc030818304f2060413f4385815a0284297871084ff1b8422a84e4830302b40508ecf03be15bc0c0427987ca01845ec84011709060e1f280a100c2004c04a809703060cdc322863117b2133c5c24195832a01845b54275880e32820cac2790329096e09e8033039b065c3914195839a0654764817d00ba01846508197018600cc1f28203080a154c28341cd832a3b240be813d01860284030805f00ba004c0b1816b02ca09e46758ca1184a32fc0cb809304ce073435d827519c633d433981eb0522096a0e6c01d00ba0184650805f19d607346c18e4b1a2d09e62038ec8839b018400e828d052a392c67d419b89aa1bf47044195815e02b4030805d003a007c0e68197032a06640cd8c9118e63264652827907d20d9428b835502b2193419b82650bbd09e60e6819700ba01840cd8ca516ba3b240be8d4500ba018409e80c300660f9405880a1096610f42008c9b00c611543378c090cf215520e6c27907ca02c405081cd096610f4764817d027a030c019806100c619bc33c8555168109e605880a107ca07342598ec900c211542008b86839b3b240be813d018600cc0e687130d5107362a98ec902fa04f406180ad00c200740e6816304f20564606427982ca058c03080ad0142007400980950a561154226827904fe056c1c28b850c890e160508013012a1134295806107fe0e143108b890ace146a1c2c0a1002634dc04a427f80c22d8c32242798142058c009809302ca04f40618033015a018402f805d00a2007413c827f02b232f46578cb5197632c463983850ce603842b1866e8aab05ac2aa456380ea07b432e4555817e021229bc0ad003a05d40ac44ff80c2016c5d18bda82fb05f41f2850a899f0f943e7442980b600740098633022e2c7a006c3050019101609b8db900c50fbe2038d1a87d302b400e816086af147c40241ff8d0210a20bfc6910e0614da0bec17d07ca008400e801302fe14ac29683b903fe044c1ab43d38cd2130a0ffc01d0026044c030805b03fe2e841ff8c6083ff0fdc1f48b9e82ff05fc0be83e501620284259845303fe13fc1abc06100b62e9463583ed18cd07fe1f28edf02ff05f40ff806107de) (ReplayFast.packedGroup 6 0x160c2cd4c1d8b023b842f38c6b0bba305e0fb8a6c8d2333cc67c826b184509be04f80a90d2109b603f8c8e84d309a46788c1f04da337a134cc1704d209bc60e4c17982e09ac66e4caf866a166c2cf862b04420ee2276c15509d932b614d82a10bb9326e64d8d8e99570a6c1324ba381462e8a64ecce1184609bc67c41af835e04a264dc5811c3631aa64ccc730e99323e1c5802e98f70e2c338843a98e72f146208ba5026e30ca5e2c6a1176a04f463d46a1826204cc5e24397872e10ea149c0e31b9a1a841494c6b8b02383c2f081f1184d31a60a9851c959f18e4609862e935326a473f8ace910b309c70744fd89fa2212633c31d01e618ba5edc3f1080e2f6a630c59b0c560be2613c5e10bda09922c2c59b0c56160c2c282ff184b04340174c2185b60b740174c1385be0b840174c0f8a5a1912606c0911ccd0d766828cf906ba3332604c63b0c5d03ae07580ed0c5d2ff6297845c97f714a428d4aab83ce061a533c5810b5113e6044818c89db12fc28e44df89da299c27c84df116513b655588a509da297244bc897114f138427d88a694cf299c271888a953f004c010805b00c20ef42104a6588fe108a44cc4ef1141225e44c84ef153d22265fd888909f2138c532450389ee140c44b4b3180462cc25fdcaa9114613b452d48899112137c4584bf98b82172c4d04bf584ae01041284b198b862c625f9c4a908452fc61948e0692ab1f444aa4a4f874e293a598c015022e2cc25f7c53107e5293e1d28a4e96b314b46ff864e894b129424a80b88b1304845ac41978b12065a5f6c4ef11812f960e4812118ed2f761038217005d2f662f78e830c2a372c3094bd785a612b430c48a989f613844544bd58d6a39825e9c10705cd2f3e0148bb895770ac455d4bc98d7e1a4a5dec47b0a91128624984a09777092420f4bb983160634022811696c72d8c2904ba3816a12ca5d0c0b7054e396a5cfc0f302552e5631a8650972708642ce4b9183921572110c10f04420bfa5c4c3b30b311eb608387ac953b0e8454e4b858b7609042104abb83920d8a384c7090c7929a610d859e8faf13cc3eb4a5380061d32278ca5309e213f445181751551294e52987d714d1294e5508abb09d6294a534ca6909be2b625b1c47b0a9d2d5e02d8061014202c459e4b4186f6091c1be4b3d896e107a59ac5d112e5297e2418d5289fb140427384fd1105221644284ef0a06297a442c88509d622a2598c07b00f2063a597c18b031e033c0f34b2b8c621912588c639047215fc2db43db8b7616dc24083da94ef03ec3c0472181022cf20b7c08102dd0fd620183fd07ea346a234c7210c7905be07f846902dd05b6040816c94eb1614104859a94df1614106859a94db35742dc4a63809e0eea506c0cf0125221e26d84229027040442e469f8a561a7a403c6270c5616d2402c2d30c351fe627989948fd30b441bc47df9b3a186a3ebc4e109ee297a396c2d10e591f4610087cf9d8618f23d6ce5d07dd1dde25185788ed70b4c6be4755893e184a39fc04701351cce10082e48e470e5c748471b8952184a370c2af0dc11c6607d8e108e27011c04a471189e63842381c2590dfb0684144467188e219c21e9c3d30c791b6e1d386da8dc3121430d46db8212132617384c90d891b5e0e281c11171198e19786628da71dac174458b8b1623ea360c327062d1aee00187e28d5f000c3ef46a981f60b9a250c4a101711a9e6b1863c8d3f128c2ba469d858e0a2234cc02b0036045a348c1e7031919ee15d861687330e6433d468989c213dc5314683835e03bc0ad468183fa0e742ce467b87161662264c6f5099119e673e84c48cef042408388448ce71874322467188fa185a337c4f3099519a616482888cc70b0c144465f875e167232ec4a30c35196e270878a8b9b13cc3c545bd834e02e22d7c0030f0916a610a859a8b17070c43d456580061f42278c4f109e61374532456382123974265455b89ce225a246c0c709190cfe10b8db28183039c38c40838182020a149c293067d156624085ae8567030415944e587f213922aac5271ce915362e08a748a6f0a7c72441958366065227fc52f1d8d135629587ac89a30aac6ea44cf81a61b6a266c3291c2d07de15181f688df093430c446d89060a9c05c44698d820b9a22ac4890ab50ffe1f783f78cd234ca1f9c1db1cf50fbe0838e6087d30d1474943e7819e1c6a1e2c62b0b7508be062822e878718b418e438581a60262117c005045d0dc624181b90c9a15321abc04b023109fe15b822284f3172c2e28a0c84eb138426c406380c6393c65642278b9a171c2e88b10840722242e2888683eb35941fc86e083db16fc2e685cb14ed07965388a6f14d906860668de8823706cc08d41978b1600ba0cac47b0a2e15320c1c58d0862176a0c0c52d1a7d05fe0f7823a82fb0124049417589c613a42778aba8247048c0a6c7f909ce1fd2091c4f309c2201a070c75509ba1d4a008c52f0321000e00183f900b6004402e8b2280ab0154393401187ca142c00840bf8bce16e2042c56d0c8900460be801102661d1a031c16b02ca303a02ac70b0ac100460be8011026a3b4c00140118006060c00883c50ea500460c1805b02fa03ec0088bc5166a017c5e7808500060f9405880a100a20154181830517ca018c1f58beb07de06045fa8b95070e048c0b5843d0e76)))) (q (q (ReplayFast.packedGroup 6 0x49205ec0bd00cd301e22e865282cf301c61c8167188105966088165181505a60b48ca897cb3adc0a1813719292f1e2c08cad1b492ed6198818c83f307e41324b91836203da597c47b1d2929de0fc8d68923f037c25a4473881611ca1e7c38708ce0f3a460c0a3016a12d240bc1b70259203e016802b05c61c3a3e6c1fb0bbd1f2e48f883f039223f236fc0d50352079a0d7cb2f0352062a077c0ef035d1a1623c839107c5002e36f83cf0016003c34247998f3228ec43f81c312051e663cc8925038223023ccc1c9038a21123cac5250a7614723c1c1fd0f9d1dfe155817e8ebf13841e946f78b72104c12b46e18dee1ad436a870706c61b842b0474d88f610ea3a5c599184e112464d47158b0e16da338c6710bd6176a2afc32d0abd1c0621c851a8d1f34c4128468786461cc22afc3231bbd09b6027826c8a671134710422f851a08ba274c1a702b1014e029868e854701f415180b883f709940fd85da86170da4322409581a611c42268095003610ea184c5f719310c0e2c085dc824717a430a410b8bd21772032c6870f9d00ee3d784e90006048c01d87b702160194357874d1a66048438e83090df21c52032c7b70216019427481210e8d072e67483051a09042e273830a80cb048c274830300ba142464a832b00be322402d8bb500c2328c01d87b700ca194c653833b06d614cc64683090e721982032c06100b61424211848509d20c0c02e8c9506560d6c5da877f00061edc00e80130a62045c0e58c330612157c3a78701021604240cc80648abf31cc69981bd0abe1c9a38ac33b0ca614c426b46e7818a019a354c71516ad13a63db86a90a621b9c3a387c309d234cc393870b17221e92373c1230f6e1d2c3be87450f4634cc38f86b50dce1e6a3a5c3271c511aa6091874b0e8e1edc35481c90f491aa635480a1015a079c3a3806100b60074009875f09a62f0c0998117187d1d7e05080ad03ce01745a8474b9cf21e62354c74702461f0c3bf87b709d218f43cc871f0d7e02b40508e7903ce1aa402e8bc70e96310c09b8c348e9704cc09e8c7c82471e5440787b70ebe13a4418863d0e3e1ad43738802807700ec0918816861713a43ae403b8076202c185803b0f961edc05680a100ba20c431b87a30eba079c1958be480770c2c01d874b0f061f3431b832b14ee3b0239ac50918e500ee01d87b703921d1a01dccc90efe0c2c01d468783fa094a01dc7b70c7a1ca436a836106c60a3c0d287350e4e1c2c001805b00a2158423180cb0d0e19b43e787810076019c7678b2497c7325c6678be299930c2c6648cdb06563384760875299c3332407d87810f19336e31b880e99930c2c05080ad03ce1edc058806100be338431c863710521f342a7875f039233242d38cda99c31edc3a3863d0e3a1be46b787988d9b10cc6f8430b8d9a205c18581230c7a02b4058854919ea1c7c35f8ce099eb18743d9c3311d3d1b3640b830b0246187431287b319e214a43664cf19d0a1e02670ce8505cd1e3e28085f286171e343db8795102e139c31e871d0d9233843c7863706161df23c7c6f909ce1e3c26c4ce18c6e1df409087408f1f18d42d3878e902f1e4441886370f46072e40588171002017400e80130eba045c2848121020e30ca032c0c30396364c03246cd99c214721e5c3c907961b32670c0ad003a191419881588e031d3c279846880af00d402b8db08a6b00d438e80670df219b438084d708d614d265cce3700cd327e16586149933018402f85b8902f048c40084dd102d2ff60488bfc97e30cb45f844ed8a5213b215cc2c9057202e218ac525062931860268a990225307e01f806e983b0ccc71346038c6a180c3284c098b3229d41d94805866619123ebc04d07711aee2a085788d3b03746cb466983ba11722f9c0ff0f0116162f98dfa89830a84722445d86920d1c05c43158a7615e2149cc5b17c204cc64a4221811219a2078c63101e20cd410c8c610b360ca43158c0f0442307c297826f0d761612137c07b00f209ba078cce101e20cdc04882150d3903c635d8ce10a5e03c425187630c360b4c28585750afa074c6ac425d80f201fc22e40f199c2338c672850f01e2007402d805d014202b408b81e70aca1abc00187d7193103c60788dd8833f139464f40f18b0229d46708ce519c60eb4678852f01e212fc0aa84330a41054618d823f064103c60a8859b14ea338460e8c6b089210b43ef826509e2338453a8ce519c60eb4678850f02c618c412e80f301ce03c43178c0906260c541818cb919e6341462d819f0525097653a8ce119c6143c1d68ce519e2112470e859b0046097460988050982061c30d82470a6e335a402c0f901f607f41ce89910da626a212ec32b06a208ec6798d05192a0974674415194ea33846728ce3075a33c40a8859b004631ac224842d0fbe201405c4cf1805e32dc03d8079013e02a45554ced84820c72675c2bf0be21862673c6250c4e03e2672c3b514d1338e29786311ad533865338c9a99bf18e411c83da819b033404b4cdd8662303a66bc317047a166c31586230635334e19881db1bd53346770857f0472334410d8db6896711c42594cd18c7216ea519c6a7146532fe06c8256997b069c0b04cbb832206340748e3a996f013408b4cb58bda32b430b4caf9d5e2f0475a8b9c92ef26942e48976991f179c2ee4c1f995e) (ReplayFast.packedGroup 6 0x228c41c8850914703fc080895c90b7216c473810101fe261242dc8a31086042442d4a8193d617144f448f1951e242c2e68a8091db1b1434a870b0292101c2b048bd839207044784839917a23b40838838917b042407f886a90fb23d40848964908322f443e81c510812afe698823b05560c0a4cec929133a2afc3c58b1497433494290488981ba3592116c2950459088619882208d972e8436546f1816622222a6c0df0a9902f619386f0806300c405e453388e214ca151c05f0545366e2958e8c98cf106460f4bd985c2319a5d0cea117b122261a38ba08183005c06046a1826a1a82281c5031111365e42482568283145c0a04d95805604aa1b3c3670c890f0e31283c283ff07140ff4b4782022d1a6c9c3270d99360e1678d7d83ae0e02694c2d5192d300e64f8d29180508ce2a182329adf142421246e5884a1b942114d6b835a36b26b2c477121d1bfe26c81470d2e1bfa668ccd11ce50fde08083f70f75358e15582568eef14ac3bb4d5b85ee04526acca2d0212240a6a9c5450461351605c85430bfa08c269fcd39017215146034d398a86376a696c5f71bd934ae28484a90a1534a623b832f0fd2381c06e890e9a4f160471280f0823710cc08d84bf022601340228554998717842ed82a70c09140e52884eb0a05294666184ef09f62942661c88109c2220a64ccc990c35317e02683ba988f0c9408a4b1982422c625e5ccc3190204dc5e54ba5855208ea191c34506451b365d2865286e329ec31486cc86ab0dc46238355066219340dc82ad06b20c9c3fdc2cf07010dc61b883550662064419883710ff619121aac2ad037219341aa43718a5214b41b84c478c9a06e41568d5700f60d545da87430a5236520e6c13703990b7e31582e105be2e22300c6350a7e18043274c33875e167a5d2c37b06f21304328400d98be31446198ba5188200346234d2582b2057c0d9851a9a470064014811299ab0aa46e7481390263354080810910ad335644f80ff1301330631a8652995311c421d4053852a014a649c18d008a062a5e4c2dd02552c6607f814517920b9a107c4bf097a083a587c79903c63332113c633184218ba0f2c1e5044e2c642e785c9161d2c661138b19162931be29e8442963316441138b1898d300b413282a7030531962198dd6985333042c98cd49813380c2ce4c059b1e013c6ec4a69857e32a21d9cc0914ea380c1d98a6898070b2c30d45ed8bda370a5ffc33318420bfa5dec33703152ade199821118690c8e19682d90abe0c8c6cd8378954300ac00d811089eb13d4080810711c913d648880ff130505d60ba84f509f61404550491392262ada45fc07f08f6390a27ac17509ea2b6244dc49d03d113d60ba84f51551156e6498c5902662f7a149c55b117e228c26e88b0828306cc5de413b852604ec6178141175d04ee09d81351739156e44d84f30ab50c6e312862d06352f961988e0c852307145b74075852201d2423cbe5108d2f0629388058c6620125bdc4e11cc9153e0dc854e94f710cc2f0490f855a391a343c33106f91536150861105ad07b6196868683cb07942a681ed14f50a5e302847d0bc104962288e4c813b037c092400180020272116c305045908c632786230bb504961508d96801f0c142d383f909a60494007823080130a5c0044053818e014a2d2c48107c509ce063806680eb01d413940098b4a243c000c00100122dea586c3371ad10366169861b01b2096255ac5e90ca124d617c87310096044a46bc4fb0a022ad246ac2c719f505960b28bfe90c327bc43c84f509f62c32424c17f04b1211e6668bc1027631da0a1c13b0282050c614483590c22192222c445106a235c08388d4906b03fc0808934888b212441a8109108d110e2948c6888831104632443f887e31bc2218c04887f111421f8c029a3f14fc1194d1b809e0ef266dc0490c62336a68cc04d0231336e1c58cda921f0a5c04e47158bce1c52409c83f121e041c47146778cee204c4744c1f81b2307a68bccad1a1f17b430a4d079c2a0cc408a4d0587f6349a67fce1b076d2cbe2278511165d2cfe1688258903f020459d47c1891215823ddc4e1098904be3e48b3f025d059e03c807d1ca9018e0318166825f207c3dd85cb0f8102a605580a906b204ba67ec2c70c291b3e03f807d1d31174e01885d3017a1b3c33a4c2b865e1dd25bfcdc70bbd207e3e4881e91530b0c3ba4833815602a43ba834e878b189c1e2482d824230aa413c6350b0e22a240fcb7f104e207c2df882d1cb220ca171c02d00560b8a67dc33304220a0267bc0d5008133d621685da99d317044654ce18c6218cc4cdcbf9133617144ce47458c661e6c3a281070ef907ae0f582e499b711441de48c39186333e2e288c4956f2adc280889e922713cc27d88ba91cf244c08388e699932b0456585bf158d32a62fa8614957b17142e58abc994f2afc2e08ac49933130430948ab89f622aa64bc4ad0c350c8631c8320991f161c2ee4c8d86521fa263ec0eb005d310e11c8c0b8bee161c60541b586320c740da8c670251302e31a85b68de30cbc1a286f0823737c408d851a915317dc2da489b9152226a493c1fd1b1d130624184c082b7172c49340cd8a4a14b40ad403d807a03320b4c587191d0596605816902c930e607480ed0a3930d61928dde9823179c6f64c0b82d60592092c5a7052a)) (q (ReplayFast.packedGroup 6 0x1edc29685a704550c2631e87290daa0a54146835e8457018402e8b5d0fce30c2114c0c5015e136c31e87270d2a000c05680a100c201740a281470066169c63c81e71b2215a42a98ca1194a031c2318273023f19d437681058b8a1242062c009016220943ae87a5015a0284030805f00b603144008107020a03f43c883250f46047c11481e7045604cc5e185a7177d08ae030805f00ba3a8a114c009016220943ae80c51002041c3c883250f46017c02e880b02422d5400480af016220943ae8801018a041c3c883250f46202c09085530f4a041407e811f0e72136c00180ad00c201740288229045631e437f84d91b2215a437d8ca1194a1ad40638463091a32e41cf84c2845702c42d38824823f1ce4030805f00ba016c028813d0262071c0df8bb3175608a411583cb10150316062800900c2017c02d801d00261d74405811f026e04843d18325022e3a9c5cd411f900202bc3ae880b09b6398437786f909b2017c02e85a716a9031605784db0eba200440580c50f4604845ea40c5815e0c243db80c50ad2002440588010eba136c030805f003a004c19281170f22047c3498145067a31142698c48867b01842d38b4a823f1ad41f740c590161d74004806100be007400980c50f460c9408b8c3b0b4e30fa062c06100be0174752405780ae1dcc02b873b0eda02c43b780ad0142077c004806100be017408f8e85018a0c947528764823f015c3b6873b1a661c7c35a8e610ed1031639d805d00b604f40988b2280af1d1c05680a103be1e94058806100be01740e0833d0ffa20043fa8ea30f4a34cc393869501621ff439b801d0026044c05680a103be02bc26d80090006018402f805b0242047c3cd83250f123a1436980c5173230ec61f83c900ad0cf63d281c1015a02840ef801d0026044c5a34309815e154c284414d8a1602ba058c3090f8d02be19e814d061220c400480af00c2017c2dc80b10dba18e4195882f0b96208425dc2191b1d053619e814d10521d6441284bb09de202225dc4bb0f4a1d6427181bd03821dbc29685770a762042271c4bb00061f6c02d80610846127441287a510461d6405680a109c6077c4048d330e521b542028779066e2a7c3188d4689c712ec02d875900ba00740098c7316da044c7588c0e8977016c03080030fb6108c21088230162028425b83af0c1e206219ec14d00061e94030805b09c63a843ed8759104a108c19e84850f6e072428084ba89c705346818828801f11ac00743d396e2168c5b5413580ba016c0a18ba9026a2e620a6c14d00c2016c1e98421101620043ae8009003a138c33781210f460c943c88cb7020e2d32337c06100be017464485a7194516be132830287a71abc0a6c14d0b8a0f4a0a6c5af0e3e18f43378d01067a0532337c5af0e3e000c5298d330fa516be2e080030d7e1ad433786d114a61f642cf854b03fa16bc17581070ac919be1ce866f14a60cf43db874f09e6130a337c7a5015a0284030866f0aca0cf43db81e70a02072466385a719b119be1ce80030cde0cf45d387d50d3e14ec3f1466f89f602b4050805d00b61edc0f38bc50cdd0f4e001806100b61d6c3ee8421073a1ffc27d83d28da3018402d84208317062c267818688d3139c23446618b8a2062307c5cb0b7e20922c4c33701220a222adc39d1bb10d4e030805f00b6108c129849d042a2a7a19ec06100b62fca029c21904a900263a387a500c2017402d801d002600240298117027632bc7608569067a1e444058107185e315c2698c5c867b017402d8013003a045c09d84db067a1ec402d805d0026007408b8caf037a017c1a9433d80ba016c009801d022e04ec26d863d0e3e1afc5e985890f19014e00487a707ca1e94056806100be017402d801d002620043c481170e6e04ec65781bd1b22156c3fa8d330e3e1ca435f86d506c20cec18b879b05ce048419e810319222ebc640846100a50d4e3be878d062e34cc19d86d08397072c64a40098f4e1e9469787c30e32200c02e805b108e136c31e872506a61fdc665846b0a621cdc00e80131d66044c02e805f00b62f2c42383e50a121fd473d84d3090a12a45d78c770ffe030c0df86610012183a3fbc05d00b6211c5f185090a761fda38cc05d00b634bc42387c30e323aca5eac14517aa1a4a697c0ad0142077c0f3852d1a4b0cd45db4d1989f613bc3fa4d05860a37e23d3c0030f4d1c6626d87189a07017c03080be9a03018402d84db09e6108c25487b689f3075c27c49c388ba1b32245c5db0bc20a9c0fc4487890e270c24489d0890f121c24589da818b071c35380c502911eee08087ba8c1318243068d028b7b01ec2de45158c9e0d621f5c3eb1a090a4e28a847b072d05d60ba829298fb0f5c4034c4d8c5e2e5e25f84bd005d15463288550971315f40d68574963b194c2bb88890ae90d5e1ab8d190b39115e22b8dee8b1f12bc30b42618b1e09842ee47c586661f1244cc4e111312c6e25f80f888db01f423640f5836203d258bc05b007e31f2398c6230bb909ae59d8c4d04d631421a8c73106a1116e21b845a8c1734bc3058d0089832c6c58e85bf162d116e29285390a3d116632884c10ca505f622d817d08b12c5623e8e9494df18dc29d8652930b06cc0ae495d875e376209cc139172d239e5378b88842725a447c810913dd08161028213005d228e54c8d189073) (q (ReplayFast.packedGroup 6 0x1d743ad80618b961d5a028cb4516d20c143a24035802618cc00180010586007c3188223000a058c1ad805f00b600d2018c7a700020014198816300060b441ad806100be016c00e801300620ca41bb836b064e091c08b841f01622d5c297859f002202142268ddd00660144182803596ca2c9c5b9803503990146000800300620ddc1b58013003a0ca408b87a700b6018420f82d101622d5c0028331002211342978ddd0066058c1ad8b691692096c596403380c2017c02e805b00a22d7c5a78b4316ba2c845ad807708ce030c019813d03321c5c14a8b5281631e9c02d8061000600c420f8013003a00041948117000a0b0c050849d012e334a018c7a700c2016c0188421000a000428480ad8a5a3852042c00300020b443d1879f0b961e82018c03109b6004c00e81170f4e0014001800105860b4402f805b003e09540fe822300ce3acc0ed86a880cf1d743e7874080631b443d34009810a1d72002c05d000a017c009801d006204440048eb300b604ec01d856f00ce0952004c0ad00620022002c0ad00620014004c00919e21d02002c0ad0002000c1bb8013003a00c40888004815f13bc2f9400580ba016c057876d0f1a17cc07f8004815f02bc3b083ff0ed102be699871f0d6a13bc2f987bb0f1102b6009801d0062044401d80a100060004161809300ba1d743bd877310161e4407f8b3b01021fbc2958067015a0c9c3578c330f463b1441640ad8eba000c000805f00ba016c09d8eb309b606f41b7831716321e8a033c00300020b0c009801f048e088c75986311bc100c6001800105a2018402f832900ce133470983c5006220ac307881c8063000c0008329065a019c180805f00c2384c1e28030810b000c00082d10eb60ca402f805b0b96095410c875680cf0074009811280af0004030805b0846108454f84531bc100c610c800105a2015c018866100af17042e588228063000416882191035000e02f805b04ae000c02d805f04a607f43ae80570f22200408382e90d8a1bd41f7880a80070004193805b00be094c0018057006202b426d803b0ae618f438e86c9010a1e243fa874f0f3617cc6bc80670ed10216018805709b600040588331010a187405740b18c7a1c7c35a8e85098902be26d8003006212a400081fd00c2017c19880850c3e16ec3e78ce0815b00ec030805b0842000405680a100ba008400e8013093a045c1a983bd012e18c466980af0ae20024639873b019a018a057ce850026007408b800100be017402d864506e60d94004800c8063015c0184075843e0a22032c52b1c2900c603a80030002019401883270efa02bc38f871d0d6a1be475c87410a12000426d87890f1a1eec090876117de135a032c00300ea017c02d8eb909b60192057c06100b6221c31e40758006015c3c8875d00c2016c20f839d1002041c264406786761a1a02bc00100be016c194825680071abc0188001000615941948a530f0a0ffc3e9403180be016c12b400b826e04c458f40099a321d4c270874e800b050c09c813480031d1c3d787ab018a02bc26d863d0e3e1ad4000800502623982002c009015e136c062863d0e4e1a5438f86bf0002002c09080670f360c943c480050206052401a82ea800b00143d28009015e136c06280310c7a1ca436a80670002002c090879b064a1e241b0871f0d7e07ac1168d850cda0d8c00186e700ad019e000800b018a02bc26d80310c7a1c7c35a8e610266015e030805b164a2ccc2b484d31671002e05784db018a18f438f86bf0fea002c5e9878c80631424057400b800a000406280af09b600243d283251a0a1e72002c0af0a12016c02f8001000a04dc0988b9b1d6210a46078056800b02bc00080570a5a000c02f800b0062019c099800518762d943f3400582c6017c2b48c4902e605ec6598c1b033a0012033c05f00b62efc2b48bd08063000426987ae8017058c030805f00b62f3466281330ad23114677817302f6068c6588c19000b039418f8030800302bc3d2806100be01740008c85001607243db800508d611846458567190d001602f805d00b600045d5800900061e9400581c7003a02bc0a681c90f6e04f46168ee318fe00d403386750dda19b436c80c509b6001431e871f0d6a01d40828c8680eb018402f805d190a10542548c830b8a0f3473087fe8017031405784db000a18f4393869500be017402d8001175601846428003015a028463a814503ce36440198553190e09cc0638461023d001602f805d00b600045d58061190a02c405784db000602b402887bd00ea002c63a871f0e4e364435a8695190e05143fe80c708c200cc07e800519720e0c26140758162017c02e805b00022eac0308c850f4a031405784db0012000c00e81c9038e06fc09e8c2d1dc6202463f85350c79000606280b1015e136c114800110121ff431e871d0df209d423584d6801703146fa80ae800308a4005800101621e9406280af09b6000c40487fd0c7a1c7437c8275045e1a9a000c7a5018a02bc26d8003038e06fc1848000801708a406280b1015e136c030805d00b62ecc03a88090c7a1c7437c84d708d6002a03ac0c5015e136c0a386970ecd002e02e805b164201845d9822900ae000c3d2801f0392071c0df87b7001601d42968295175a2ec458686448453018402e805b0452169c5d942298f4a08a40e4813d00ae) (ReplayFast.packedGroup 6 0x1ec44d283250d3b14245c1469789ce1a9a349c017012d1a2e3458a730b922c4a345c5c10b9e29e233ec1d1066214a40a9867b9926025c5da431d974203a4290412982520c7224dc5e70c25030e1a18341061d00de0618036861f126c25680b882530b64187812901ce0bea33cc8b3114a217432d8844819b02e40668dfc8ceb15b430944a5825e128c34f83b3094919be163872e8cdb232456183f7125519a63348adb0a0222ca334c4e717d9199e29a86618c7208e438a463f8a122c3a263c5c115ca232c27784c7158918a60ce8424898f041c31e871f0d6a131a307c5930da517e62768bb8898f131c36945bd8b9e002a29ac5bd0a6a17b62e085cb1429120e73c848307d116f629a85cb18862872263c593098d169e0ee8327059e0dfa01dc5250075168e292857d0aee14f40ce458f89de138444e45858f72267a29cc539086e146a0aac1551635159e7618e008acb078c5b3455389ce2b7a07fc0ff11da0b9a29bc0e700c5042608486788a6b284c5078c4304f1138e0ee87fa860f1b2418344d98bce386226bc4c917e213360d5866703c113261968c8c818f031c52a44a589461286295857c8923076c343448d8bf217ec05c44798bf23a5c23c8dec820717a40818ab4826714fc09941038206007a15bc2b7058a02e2243c0a7016a077a1e9c36f07a511b61a2883305d5063e2a08652800b00140c744678ca6297c328446182c22ed2088c3370221035e12a825101ae01ba0d7ce35035d11761508d6286d70dac0fd80b901a637aa22ccd2305fd0c7e167831e889b034404c4001800211b2215c0010b7910a600089c287df000462643e780022e5a1e9c00108b108160008204879f000447343cd800222221e5c0011a7d0f2600086cc8767000464c439f8002300a1cbc0010ed50e1e0008c0885bf000416f438380022ffa107c001041d0dde00088be86d7000474441978002065a113c001044d0d8e00085ec86a70004345426d800209b204ec00101390cfe000890e867b000456743238002380a18fc0011b410c260008c06860b00045e342b980020ae2175c00108b90ba60008668859b000434e42bb8002161214ac00107650a1e0008b5884eb000461042738002129212dc001182508ce00084a0846300045ee422f800239da116c0010cf908ae0008e448453000471c421f800214da0fdc0011bed07ae0008d7e83cf00046d141cd80020cfa0e3c0011aad06fe0008dca8173000405c419d800234d2017c001005d066629d8df2806700042f48e5908663194019814d1aa6097c15d8d771a8905362f4843318ca3b340fd8623054a2ad2019c001016e029c05a8032829317a46d5864f0c4a188c31b851d1c66042a0a3c2cd006904de2f4853b006a014c6d586250c6e042c719879481ef03dc28f41218c6e048209ac0010c6a1804603413380021d8c251854105763942098c6270c560b6c55a8d6902150496285857c824300041a28d92809301241f3411f8a7e0fca08bc637064504460488286820b000468f8d7f0cf5040e15281fb010a29da00fcdd7003e042a070c12301c2184a07ec0010bd2184c0918e590462176c6e5862315690396163812281c3000431b8e931b96193a063c4e114c1031600086cd0692270c15c8d7c8163209c050ca971a59021631283970526376a03bccad01a20b5a033c6b500c3156c261405f8a4e10cc5c8851e80bb0e1c1e784670855016e52d8a4f14e1015e0008b970e0200ba029c5250a7618a4311851b0baa00d2028c0010d6d00ee000853b0ea22c7401ac53b0c9d00ce21b8d44803f16343a6401382422d82005c9d31392275400989cb001626dc29d8009139e171400f89d08027275400589b70026007e2f48e188027274400f89d3002623ac0e188668063149c2198df30a3e34f425f8158804304845a8401f93a600044ea800b136e27243d4801f0bd200c431186351d9a176c4e784371aba00846d5845d05aa185c2c7870d07a5008600089c913aa007c2f480310c46176c21b800b136e1ea42a28020806300044ea800b136e272400f87a9156a08cc1a480219ae2048a00fc9d10042007c2e589cc804327242928527139612c424384fd0a0a2e3a00fc63113aa19142e28d8f139e388c6ae88268027002c4db89c9066214a42e58b2b1399002e4e480130a52002c6928958803b14ec2bb401391d6004c0e088668027274c4ea89c90026272c52887670daa149429d800b12b21a9c15783610676194c6d586550c4a274428d82b10bb233ec49d401391d607142a989d306b6219c0f185010a1a2dba005c867138e1eb44e240098bee3a02002ccbd0321000e000810f1849000600280310026008400083bd0a5e31b400140018002004c00e8003022e0ca402f805b00a5000e01880030042004c00482470016363c1de400b8012002c0008005000614bc6ee4009803e000400182d11d661d743ad8061003e3acc3a7800900621e9c002800300020b0c050805f00b6004c1d78255012e07f466980e100cd002600f800106523acc004401f80161e9c00080050006076c00f84cd0a12015a00fc001003e0012005c005000218cc005801f83b600ea005c0130c66000c00082c3003e18c4111805f00b6002c1b58254801702840018001058600c431f800506620644092863105a2017c02e805b0d8200cc01a80510016))))) (q (q (q (ReplayFast.packedGroup 6 0xe7e313839e80b306c40ae400780b2001a08dc52702351a5616c8934860b1f2418241af8d7206ba33fc8fb107a072448e467d809a372233cc6b902560b7470944ef89de138427d886c89df21ac27789e08c172a74568439f8c5a0e7c3ca440d83c2037430d40e18fd20b4420680e08c131824305467783b614b466980e9176919b650a85c1141d199e051867c8beb0ca45c145f1837238aa13ec27d1c6103fe19480fe8b9328fc2e08a428b5f2b7c2e08ae48b0b33a446240ff8c6a180407f415b8b0a17140ad459791322a9c27d88ae8b1f06843f54585925a17044944583812626cc2e089b48933126425582eb026a1504301819c8afb070c2b0455988ea11dc28a45538ab217042a98afe8ab32b942738b028a9306fc32745378b82286229ac423084a0f5c1de4313858e0ccc46a8d3104220c4a27bc32b1b2d132e48985c108dd125e56484f3160d11ce3fc898088df235c35444598a7a0e5a222c10f042e081c207410f866a378c180810f04e9103e19a800304ea0bea206c2d10fd20e040d583590be208dc37b8cea87bf0b6c22c43db87b215221b2c08106c90f0e52b85c514b10e7e29d80f50ca50e365ed8bdf07f2342a1b2c10116750d2e3188d3685c313b40a2420389ee002a0d2c525174105461f381571be103fe1e4842905d21fea079c4eb09ee2a8a071c12f0d9503861ac80a5046e2fd2049c0930c6e038c318812f0b02310c0708d8f1bb216a453a81fd0432086c0d2802b05c218bc1f780f302a235a41818d8b0bfa10ec1d780fe834b160431881a481ff03fc28186d31502280408385d104050cf619b8b2a83cf079c1bf4321814e0b5a18dc1750d390c4e37e8252861b16946e0864e857f0c0c6c585fd08750ad6075811284b70964186825282ab0d2c2fa8e9281ff03fc2e28b3481ff25d42e489a08127038c07f8d8f0432261c0718d8f043203fc04985c5134a024c12d84fb01c6363c10c85810b52376407f8639047211e40aa8e9d064e091c4b88937081a0ac45be425b8626024c2e280e31b1e086407f89a482ab37642c086310c7208e474e8bd907120552049c0e31b1e086404989a701ff038c15a85c50636363c0fe80ff057e2b2207fc0e31b1e086c53a85811bb20c6c15a8631025e18e411c8b1108f23a7420684730712055412d8cdf067a15645ec83ef01fe03cc193824706420cec1b2889718e606f46fc8a2c86cb041c27d8c710c1a314218dc2b50b8a233c189c0e31b1e086c53a85811bb218c4097863904723a741c4825b07de22da15ac09301c6363c0fe82b5159a0afe08384fb0da50ad604988d2834b0514136838d091505560978ee1028b29d410d802e823b0dec2bb81bf0af903c605280b7096d03be1b28644818719646ba84b68127038c25d80e30126030c39782d309521c6c097829505be363c2f58363048e08f409383c3062e06c419f81b901f239ec08a40c381c6299c07180f10126030c07783130a060692077c6310cba14ac1688d8f0c8a086419c40c38c7239cc2bf823919a20eb41ed409381c6299c08e80e30126030c330812f052a00ac00b895d0a12051407780e7024e055415a803d0dbe061a0aac4ad1c3e2aaa0a2c1750a12198409780e314ea024c14a802b023a257416f81451b1e31ac31e871f02aa0e7407d82be82ab055421d80b70bd616ba15ac2b5084504760718a6702ea038c25d809301c604bc14a895d018604720a2c59f1aa2092c18d411d8a12005c04d81e307be04741cf863d0e4e1a5433c8799122a19dc0a243df822a14240f18dd9161e19e43cc8c731882105c125846f049a11142cd85d704d10c6e2cc859f1aa2188c67640c3825e0a5416f832705a2363c694861b01861fa41bf83311ab607840d481a7063603e21cfc0ef0a6d0c8e2f58e94857f1ad426589ee856b1694309418f93c2139c4f240ff881e090474e409381c6181c078818f01260afc18984fd0f320ad44bb80ff11161f844828a6b0fca032a07fc5c9119e24bc07f8b0686270c9416c82190a96166c17e85830fad0c463e581c1038a22ea15fc12f064e0e7c64d41a592ee0afc2e481a4857f2b243c5892e8127063c07180f10c62143427e8a7519ca125c0f1832300560b841ef8585064a311c29a858f18e603bc09380f306220c4c31782bf04a608542cb819f0c36129c049806312090afe09782d3057e0b1c049834d00c607d4482458f8496363a2c2c0e301e2143424b84fd161d14d629a85c9107e227c42b865b115914d641d88531106196c4404323825e0c8a24bca75025e0c9c1688e19073e186c2c0874a87ef2f8462d813d19990c8e0178323075a16621a6c4a7092e02e215aca470b9228820c7c0e319a2063c07141a5920a1e2c52e418f9ce615fc1d68cde81c714d407080e282db18dc1a6818e81c7038c0b681a50a5a2b0c4648d250b0906960b681a4851f163c4558aa2834b19b45714171907a2234040884a82db038c0b8852d1a4a199c2e0816d1592233c3d889a482db05b455284ef113d05c62e08667159217044978ae907ee233a0b6c4fb09c222b20a7c5c90015038e29a80e301c304bc2f480e081c71a7c50940cb8a0218f439486d50e4e1c2c38f86a3039235ec2b086a706c2118c06581a5051e0ad4359867f010205b434d817101c6053a354c8b909e6227234fc6670b822c1c46785011592) (ReplayFast.packedGroup 6 0x15bc61c8a04800b000c20086331526189c3158cdd056a01ac05482c3000902a61948258800b10043198a930c56000c194832d186a02a43138cdd056a01ac25982bd000a03d41b785a3140903d615e80a906f60754314400586520cb461a8003080218cc549862b05b6189c66e82b500d60af465584b3000a03d471581b908060ca40018a930802095409485b1191d04a6316841f0ada043628e8a04800b0ca41968c35000602a42008633152618ac3138cdd056a01ac15e84b309c60dec2b981d5017200141ec8402800b107c2004003865a0ca400181ed05f618ac0028e070fd2135c0e88d1706b100162008329065a000c17d80e1042207b43ba821704ea18b410386330cf200146b486b30a9e04345d28db5025214240ba817b04ae01b40cb8413072218245fd8afc832f065c5fd838b085e19620cbc381061614bc061845282530014194800303da1acc200832d01c2084417d8775042e09d41038d69021a36d431581290722178a094c32908020cb40708217000607b417d862b04221dd413a8207000a35a4359810d1b6a043c2f1838b099a030c5dd410d8d6618ac1eb8807078a17ec087824106b21b44051838b16790016194800303da19e4200832d05f60b7407082110eea085c13a821902520434002417b857a0b3c12480b9027605ec45b409784921b92002c509032e0dfc6d481d7039a10e421880970009065e11e81e082530ca40018401065a0bec07082110eea085c13a862b040e04a4132810d032d0786124813b02ea072c41a419782520a5a086c62b0c4e0f5c0864129857a0c62086c5bb1d2e08f412081f708120dfc087838b0d5e107a001c32d08020ca43198003021a0b4470387e90686325c71781e0821b0384001832902520864086410f88621782086c093098103060cb8b0880070cb419486330006381c717832d0652000c3f48e0703560b44206400381c208443ba82070992000c08680c105de085c1948633140a14a40bd83e7021e36fc1bf854f0c761c8c5fd42378b1a178a0e6c58d0bb6178415386d0832f2c042df8b04821f2d8c28e410d88021324194863301c2085c10382ef16f204340e68509032e030410883d70a4208dc3598d69021e09b436880b30da5043e31283d7097a0e6c20d806d021d08de1bf81d103ae123411b85b88a430f5c3878b8489930304194832d099912f612b85b30841114e3048afc883b172c1c7c5c515dd03065bc80e101820734200823d059e0af4124821904220ca471f86790a1205d40a88847116e05ec71581cb10ca218c2e5885e82f712f429481530a42199a0a8c1d101720f542108423083a0e3c04e85e2818303840608b7902f608c407480ed0432085c16782490802142450281510d0a3704291415187b2046c25b8534818303845bc817b046203a41948211065a08640608207042e0af412484010c6614242108423077a1124229823302a20d9c6f0854703750ea657e8af90b7e2bd20bdc0e1042e00ac089410f886212da070c32908020cb4319855f060239ac5bc86270c560b6c0878b1702f62fc416884c9035609445d280e10bde31f20bdc329065a0c04735862705b62de4087840100da0ea42c483c908520e041fe817b051235a42074589875218cc194832d060239ac313862b05b6157c5bc810f162e1004035806d05ba1a3412885f50b12198c140818502f634c41bf823708f206e425b80570a1205d46888cf90c1a2bf22fac3290be91a3619483a904a207dc200868d1cd6157c087806b05b60b7436b823b0556014236bc32904a218cc19683011cd6189c31582db16f22c5c200806d046e07441c0468d86520ea42fac32d0abe13321d4c329065a39ac31382db16f2043c200806d057a0b0c13285f508020ca4735810f0c660cb418086270c560b6c5bc8b1707520af41618265052d196625b841a8beb103c2144441887228121d4c3d70489043e1948b3f0652096420083291cd6157c5bc82bd0882043c1d48402883b0e2c1a9841c87530f5c40385090842108c1d484e588ee1962220c32904aa157c15e84031cd60b6c1618265080218ac19685090cfa10842d885dc881f18ac31385fd0c9e11ec2f1421d808201bc01f83008417043c105821d081d10260fb86d10556178a201ce6b04aa0b6c11d43fd9abe0e020fac1f51b6e0fee1fd840907fa100c5f4419f833e13945f3443f887e1104631440799ee1a32200c50b0a0617d21fdc40707f610045fb43cd8c2a0e041e683788da7178c15683588da338f42f046cd9aba39047074129847204a218cc31906fd091612283c4846f123411b8ded086a02e214bc2970bb91b26153826480a317742ef807f00a11a363468300880f34842038bea8967013415a444b889612ca362c02b0036044a360cdc906010c6605280b303c104a619682d90c720c641a182d90c7204a235bc257174a0de2266c381099a0de21f6c3ed1a11070e4588ad903862462359c0b71b11153e0dc854f016e0d62357c0dd096d012e17c82fb0096353a1f6cbe107da343233ec67d060100ee31b803a8d5318dc01a44eb8556194200ec525003903ce55384eb14b1031e07980c68d470e5c30b44f389e621c234fc52510091486217852080e72054039877089eb21f427a88a08d370e84261429d853a08ea33fc30f0c35162e33f86d70b1628d227cc32f09f1)) (q (ReplayFast.packedGroup 6 0x122402a4069897601a2054c1c90382248a034c0a900d2067c50f8a130cde16f2054c069033e02a407f41a58e36002a0cfc00300d2282c43c8a1f0a0227040e4863d0d4e1c9c157870b0ac2121430c85e701fd04a620e8af70b822bc2080c1011291047e63780b8821f161c2ee81f70b6d03e62c38ecd140903b614780e18b96165a06cc3330511035e47a89eb020221d2055c3bf01c200f601680f08043055c07c4005807a001407f82190b3618ac17e4005800a0bdc01e8069066a190c3198d23004202ac38d815100d6044c31d80ed056a175418e8a048157001417b8069015600fc06c806e8157001417b83351a46054401ec00500d202ac19985e702d200f430a8e3f05b60bf2055c00500d20ccc19a8d23007b179c01e816880d312ec08f405d83ee0942028c6c518bd012e3328c1f08bd00860018005066a0082002c63300d2303c002401b87ce1472002c0690036111403e801500460014028403d9956185200dc0050b1a11042ed4005800601a402e8185000a14bc13784450712043a002c06900ba0614002844500fa02ac2408dc718221692002c06900ba0614016839509a2006c0028211058e094200dc05d0712152c02e802d09a20e5400d8069030a120401e82110252035a01ec05d072a00f41eb819e807b017401684d10726006c00184810c66002c28780d7039600f46ca840703ca012c17785aa830b01fc1c8844480bb01a402e852f176d043e297825d17fa1114036c58d18d2043a02ec05d042201b416388d50bce1a3a036c0690a12017460e87c50c5608440f085a9034a01b40f68185051107b631682451a962fec1d4406d8846139412c405d80d201740f0806d040e03c4097844481e31634002406d8c660be431686270c56122a02ec0030a1207840d280f1007a01b40e681ed043205d407f83e50b422e3402e8b8a83db05d44a0825103ee09a20e6c2a105ad03c600181e1084607b42a680f1039a096471e85ad0bc1069628484b113aa069425d83b683db117430283211b2d06160c2880483c301a403f8441088907362dc854d04ad072e0fa891f04ad06961fa81a4806f11ac01b41a587d634841f88d1c833f0e441ea8cc282530f5c6614117822e04a456040a98152065e2f3871a82f7329c565415184b20a7412a413b8c460012094c3a1074a2a5208bc3a3074a29fa034c129022e01a409d821900d2045c09484a9093603fa09dc4a90c660f7c33e86c100d6107c12a842509a219d432241298252086408f412985f218ac33e8b93023f284c50f811d8b96287208bc00302ea18fa086c16511f1008635c887903c61e644fd8021135d03fe5098537143d03d62e58ad680d303d410e80690d8208640058a130b9e287a07ac0f505f6142c5e4813b10f103d607a82190cfa167a07ac6c518be002c362850b01ea36ec0cf40f58016142c1fd40e187ba3a6c1df80b70f9902a60b48c110bce305a025c4f10a1e0d4443c82fb0c4e18b43198caf043a092412080a506ba072c0fc86911271001661385da8007000c08b8003065a10041948b79000a138c0258be5068e0d24175819d023d012e0018329065a2de400284e30152081c07086230422012c3248d690bb9012e025853f0bfa1952070c3c908520d1c1a4853f01e902a6054800306520cb45bc800501fe18cc1808a930c4e18ac16d83c9162e0d1c20140a980060ca41968b79000a138c015801b02260bec31380a88187231c46680ad8b7e2342054c58d085217f421a85da800b2de40018401065a0ca40708207042200142228d830a1204341e484291ad20472002c0e1042e08641038b790006100419683290c66001431386230c6a0bec2848113005602a435b8d511c7e0ef42f0844f0c8902a6036824907fa0bac1bc40058006038410b82190422081c319832908020cb45bc8005079202a46b4850902520ad417d840f015a030c29a86e482530f241a483470b1a161c6a88d97077a0b3c1198429084617f423f864e821b360c09486491ad2043417541299b060dec1bc82bd049238fc0a8411d8bfa043621a823681eb17f428a40ad8c56043c13a40a980da09241fe8428800b0b441e6861a80071004001800500cb0b4439740058652001419680030602085c31982fb19ba2de413a82dd0c5a281421c81a48097138c1bc8b41057a075405c4005800618cc66e800500060194177832d0652138c34a804b004603a40548343068202e422d8a0481530de411e831680cb000c0568003000a086410b8113005602a403283bc81530014001832d065202a41248381042e044c07680e901ea15ac2b8810c81eb03d40028003065a0ca4054824906f20e043598401042e044c07680e900560f8c20d85690ade043207ac32d00060ca400280a904920de41c084e316f21acc19f8211040e35a464740a9865a0ca40548379070206ac1ac82a904ad02a6002821700062de4089802b065a0ca410c8401057a38fc054812902f603d408e417b857a17c45a0856b14ca08aa08ec02b023a07540ce84250aea14ac1de411d80560dec08e857b0d6636d42958ca90bbd04a6194800308020af45bc832d09c605ec0ea837b0372168c094417b817206741ec842282530af45bc8003065a0ca41bd811d0af61acc2958ca916fd02a600282170006044c0548e2b0372281407ac525187102a61968b410ad2) (q (ReplayFast.packedGroup 6 0x7b66ac897083c71a4c0e441e183b614b4198867a839703ac1ab41c983b614b433b8460838318042fb86351a5a00d474a41b580162cdc1fc8b8a830b142c5c44167995a35320acc5250a3905461818e0f04ca02dc74a414d8bee0c0a09dc7c9023504c623b84750ca904ae325864d0209046e2ff85fd0171045e023827c822718d474086510b6a06e41ed40f1868e180a06cc6350bee34b40e48d6081531d4424c853b062a077409a4095889a0e1430b408786920562002c6f11c79000e00280030c720b6404382390c66161c0da40698bee323c0048b9504be0362001c00300d20012043c003000a0c94034c1a500d100fe1398d54800b00fc76d8069007e021c00280a904220ccc60e82c7178218ac04a8288818317a472c834d0d4502a6002803f029a044a002c08701521f1401f80050236280a043c087066600fc10880051406149c219811b05fe18b416e8ba0810f021c178803f000a18cc3228527140502a604382190151021e6c7803f000a05440a68a0280e7379c32a406b871a002a01fc005143e00fc19a80870c66061474f80e5026201cc6f1403f807e01a202dc11700b5014623e864e809b17842ed85ff1c7900fe02882d9010e0134177803e809b014416e82d902560b6c31586270c5a021c00280030c661f140988113073e122c03f8439046200bc6c781e500d60132028c0870976044c60e80a900a2000c0898087097602a417c864301e102a6002815080e703d403981c0810f021c08985291a49021e001816703c602a409d8211000a363c0ba8509010e030414888f682cf044c34f80a882770c94189410184762e9427540a980d2000c3198185097602a417981010d8a3a3c2f4812301fa04dc3228613049a0b4c342813b089504060548069030a1b142f480fd1952184a054c005030a0c9404d800300d218cc081813702ea14240f1887702ce277447b80a9182a310404081008383188c08541b38a1615da043c0871491061600284bb02a1059e4a28901144e0d945154151943628442df8a1682270014501409b8e7e113433280990136094c0528019047503662a0834e818706ac32940958bd2185c04a85da811f09946b480b3016e17fc2a88656810f29042df8a44809b078c0ba8735018501162ee85df0b1a10ea020c15d036206cc3294005800618cc0028ab704220ccc034816700823b842fb86350b0e1b2c130804505f21f140438d370306082c13a8b17009a078c28481750d72211c43985cb108230a2043c005066608440228069008234b431a85f702ce302c41384790162061438182c50226367a022c00500d201042fb82610b0e18d40b38333042218cc02281831816090c144808f070603ac0174045800a01a40208d2d0c6a059c1088c0b104e11e40588391008a090c06c40458bee09842c386350c66021c176804507dd021e2fb8c8f0706021c15181138a8a3a0201fc2dd05b6054401f81128083001403480e5008106fe2a28442808304a400282111b1d001625d80048027191c3a685da800b004c0e080410bce1b3c3658661000904ee20f8d2b0841035e2ec861881570d8c2ee404181260102025c5e91cb22ad43278613037e048a020c0130382012c03485e90c26085c06b81830eaa128c25383bb001602ac02084f10a0e0fb206bc051040e01a431980f501ae04ea028c0690bd218cc02882f70c8a01cc0858dd70c460726288864e80e729a471e405180d2000c0988e5905f6190c039404b838201a400180130c6604c417e8de305f2190c3628d230bd203c409d875500a2012c0a8413b8bd204ec07a86170c4632ac08540f19cb201ca06bc62301e2035c085413b81ea32a409d40f38d1203ca0e0c093000601a40d7c129034b18d42fb85870b6e17dc31a800919aa19420c7c1e1031d04f62e485cb0b8a28f2094c2790cd9040e2f480f50c46042c2ed80d78bd2048c3098cab005a32a2039c1490a8a150c0e04013800601a4319801303923964365807301ae05d428481030c7a1c7c35a8129066a3a7c07a862705fe03ec26289e68253078c2c58b6e820718cc08183351d3e03d431382ff01f618f438f86b5098a278a081c1030b8226f2081c1e30a122dbc2e0831081eb17a4081864e81af01cc0018069002617a476d875509e205344dc814d03c614245b788bd10dd01ce0018069002617a409b89fd00ab173c0d24013800601a40098055051e01cc43989bb13ae283c49e89e70c7a0ac43b3871f0d4e1b5435a81bd13fa0d7c34d84c5003a0c5429d833b001604f420c84ab0caa073459440739db6017c4fe405580aa13bc03940559db6017c44b805480bf14ec0cc805f1b4d01562e5863d13d6035c72940138006004c23787670daa04a2009c17501ea000c192806900aa0cd42e5852f10ea26b40d78509002627da07ac1cb01ea11ba0f0c4fb09e5072e00187670daa01cc094c8731376283c5038abb127901ce31e871f0d6a172c4ed8e6513d5015609481750ece1b540e586350bee01cc2c580551cda0d82039c6a50c7a1c7c35a85cb10ea26fc4ed8a0911ea01cc4f587bf0d36032a0e5c7670daa072c4dd858b141e101449e41cb8b9619b2094c129023610cc0ba85091a5a2d3413c80d6825304a4087c6350bee043a0e4c247024507061cb812280ab015443d419f8b16159202aca3f0b1628d451185011a86) (ReplayFast.packedGroup 6 0x16ba072c3310a5e19cc09e83d301c903e6312853881cb07440eb80f9066234ec072837881f314bc1988d3b0ce603e4214413d8eea0cc41bd8d3b002101461bb805080230d24008808b01f211b2008c52f066204f4008418183ae074404882c30cc6371412f80b9085a2ff46068493059a060c5314161837206c42fc413d976a03a465b855502c104de040852f0662191469e861d033204dc29f854104561244236808b039104de3a183f31b361254184411d8a5e02440ed83311976198a089c1db0eee128c3a182d10c2612440e3808b06a902a6448810714f902260f081e302c1019616583310a5a01940ed84910302187c33880a90442022465d40a98a5a02a405c81b9036503e608d8cf481cb1acc19f822f0bb9032e057800a8103172c04080cb01ca17b469684331401039608e80cb8b9e002c04080af0196179c07c40cb8102173c00580af0a6d02c62fb8587022502be2f48754812f366c18440818b22000c02a81fd0102025c05785cb0f9e02c40728a8c816301540408097015e170406580b081cb139c54240b19516241c3c7888e815f025c04080550b9609142e785c1015e068204bc0810f0e172c2e081ff12f502060408097016201540fe85cb0f9e2b5c065c1fd0f9e04bc3658668816301540fe85cb0f9e154c02a81fd0b821f3c26d85cf00160b9436187050b2a0e7424b812301fa1a141248420812f02042e780970336172c119409780aa02bc02a81fd0f9e136c005872f0e3617ac2548096810302041ad80b1046e032a058c5cf0b8202c40cd8bf88163015405780d88103173c2e085cb010201540fe80e5026e065c00580b1027a28e43e784e7146104f609786cb146e159c51740b1816226c409e82e5181607146c04197832e28ec3c7887e832f170452385cb015e292a09bc0e50b9604dc0cb819e838b1af4112833b060d067e081805503fa2b5c3e741978b9e04dc00581030b82172c0508a14826f03942e085cb00aa07f409b81970f9e2c2c2738aec832f136424b87ce826f172c04085cf01ca041436d8acc820b019400540e58b9e17042e580e512de25b44b58197046d03962e580e502062592072c5c10b9608e2057cc37032e30442f3823d14d9020609785cb0b82020448188ff0d9623f2040c081020623d2040c92f09b224c202ac0030126363c0408055015e0cac0cf40af80aa363c0728105038a04dc05788c9116a14ec00488c2826f039408281c5015e363c0408055119204dc45a41c59b1e01540408ae3038a2b7c2e28add001214ec56841c5826e2b42082cd8f00aa258a072c0551b1e23ca04ac63702da17a472c809480ab024c02a409582aa0414327405580aa000c04a80e50b962a344bd89090f1e2242072c055012a000c04085cb019603940e286db13d50716488887d0e2103962e589210db62ae2065c5cb17f2265c472896f038a269c4c684e708d237e4298833b198102560408055012a04bc2e085cf01ca032c36581231516241c15781c503ee1a9a065c607151e242c3f887f3019622520ffc9790d9625f2072ca290d96289204ac5cf0b8204bc0408055000608dc005809501ca179c3658bd703fe33f410b41ff84ce1ccc04c86c704821ca44928e01123503962e080e5143217a40918613055e0b1c24288d9129a07fc273894a81cb0204001820106562dd204ac081012a1b2c4e04095948e23f407285e904ce025412040e5948e03944a142378b9e17040978003046e0934365812311c6265415781c50d2e262a126c607000626643cb88e90f26032c42e4237800625c4365896c80ab015400182370b9625ec2e58245921229f432d8a84846f08dc001819b8b9609140cd8acd0bee18d401a8aae83371b6c49885f71d02209c2988917078213840cd424593060e9c3af898c846f363c54880031b1e172c4cd823382b61b6c0bd41a1953602c452640558b9e01540cb800a80ab170402a85e91431036600189a512e602c62f4871a815302cc15280aa8103363c04080a9000611bc11b40818152063c04080a9048a02f42e781030cc6002c11981a1016234b406c853319b635ba122c0810006363c2e581030486002441385310782066c4fb42438b82172c4cd87d112a1090610087208473000c4d384d91349026e2e589548103024c05480031b1e020404d82390b9611bc120423995ae13d43c0409b8102000c6c789a70b96267a040c0030152363c11c8e190bce08cc04d84cb010209064868780810304542e08813167623c410b8081125d08e616880030152363c30d8e19090a179c265863d0e4e1c2c11c899310aa15f447042398b822692054c093015108762ff83e88153000c10e8d8f01da02a411bc90d0f0221544c4897f11c2382c73740a9843a363c07685cb09ea1e0411b40a1904e02a405042378b962fe442c898d1306255c4728e5f0a6200244d3423385860cbc331858f050108c64c689571ada2162115c2cf057a22a405c421d9b1e0b44091872f1c32179c3454075866601d20fcc6431a0d033603d80cc818b0cbc062405783f2015a10cc1631071085e46e8937129e1e3c42742118a5208846b08e570c3a0f2a105c62517f5040e07e81230bd20b2c16082d50c260d4c1a486511b5618742a28102823f1d0c2968539023d081e171872283f301ec03f851e83ef2a0c2738a8a83eb16042f083230605)))) (q (q (ReplayFast.packedGroup 6 0x1472075c1fb01d314ec01a82ad0ca5039e58a8150815b02b466788c6815b170405640e58006045205fc9270f9d000611480010aa101b60368ac715ce1eb446640ab8c623372036c0031345017633186990409015e3e48064804304bc032401b80fe006c1cc80210876029c05a805c8043006c30d82d100da015c01080e5032a0e6403f82e1058e015c289863100060ce4322406d8036166c2ea861280af16042cd8581073201fc055864300ae01b2055c01b1cc6006c055839908fa126c70d86311d3e008402b8599073a045c0fe80e500fe000c0a28249072e091c05f81bb037a282c4f786e509b6130c07686e103d902fe0d480e7021902c649987cf11d102ae00d861280db147425f814480af0b4428b85111b1e006c59586130baa09ec2ec807f01ca16641c5800300ae06dc0b483b3022e18c419c8145048e061c66b863b01d5015e23d807f072d008600d807f0c36184c3ef847d0baa16642cd8e95009e0084292851700da15e2010c45902b208241f3401b8b02376400d84a919fd006e6ec8d8f009e11c474a801b00fe181c2c880d7095a03a405f80ab14ea09b402b802107a205d420a841707ca2f8461180930ba50086312858105be00841878cad016100860938020816312b40588ce7024e0d8c30a40b18b0203d2055cdd91b1e013c318807f0716160416f84ad082a03f431783ef097e14640f781f1041a062418180ab0c2206a471d8175030e018c04980b111b503f61078226817f376405f8d8f003611c474a8581009e07f41c580e500fe29d41f38057044e27bc4fd88f914161374084896881f738fc30a40e9809e3934389820d00ad02fe06b8dd91b1e0394074840b017e18ea07ac1571a2e0c3a074c23d03de30dc55f40d79bb2160467f40b393ba23dc49f816f12cd006e03f8581003603943588d1703d5006e2388dd91d2a145c6c7804f165e0e742c0829301ca01fc31880b3035a06dc29e8ba3082e105407486150bce176459584cf003605fc06b40ed93de39fc4b4400d8426003206bc04f03fa0e2c03f863b03e6089c13680eb0316035c0ba800d00c6216c3e7883680372cac2d4801b01da08fc001833902ea058c6798cf918460d7415940ed83fa0c5c1788339030e03ec4308093135103a66c785810c62184432282770bb903966d585e908f6376430986151d2a151418240e183e2099471f8d0e805b17a472c80fd0246363406f8471005a038408586230a922ad2070c29b045a15140a485291c7a0152016c0fd1b1a11c409185e9195201140168caa81b30294051834e81af31cc0a180d70d4204fc5d440d7828604e45cc40cb9bca0c32050c56909d2056200dc3270142006a032c0cb00ca024c50f40cb864e0c6a064c171167503164268893022a216c04c881f108502860aa83451cf20b440f3861a80370a5400b8a751a523864168872d014203143f4837f1b520cc47548d6b1bb207d40ab801a818b0b441a083430cfd011e0238a0c8163216c08a826a8143175c2ec88848137346c20f4091814e10b424a817c8117029402f808b086600fa046c63701e901de0ce850a80cb0d14241816d0b4e087405c4043808601dc032804301020b1c6e280d718190196021806500ef127c2de406d81b610aa032c04300ca173c2e084a51b1a126c26d89530fa20362032c1750022164402185cf019601940de80ff0b0e179c7668619055e28ca032c1750b9e002c00885910086173c06585c100060cac303843d0102058c2848d11199a18f406487290daa03fc2c381690bce30445eb86191a2a3b3421682af045a11942a3848f1a261bac37485570d5a1aac2f28193039e0a641af405d86c6184a021c0e100ba0204021800300220cac5c08d4080bb020404d804309aa0194001805c80cb074c2b98c0d085a07ec15b825f1b89017604883370a5e38b40c680e9196e226c285404381020044001832b00ee017400580650b0e164403681a513de21e44a083a51a120eec62f8a63011a010c64e816707ed01de02e850a80cb16440f2405d8022000c195809b0b22127403284331a9235541d880b10142161c53d807700b902c611181f11b0d02a624e84a080cb0194050c00301c9026e2e58ad70022000c195869c80cb043c50240118006004202bc52909da015a008c12f010202a404d80650b9600444d389eb10ea0ffc4fb409b8152173c082859101da026a008c5cf0b22002c05480110b9602842d78bf9194e0ffc2c240a98022170408980a90206327c2f38a188153172c56b85cf0016044c0088081016218f438f86b50b9602a44bd898316f62632054c63d0e3e1ad40628e650c7a1c7c35a85cb112202a43078ebc818b172c56640b1825e02c408e8bf8816318d407880b1181634e4108823f018904762e584c6822700442e081130206136450c41138b962b5c04dc5cb01ca043c04d40e58b22090a008c0810022047404080110226020400885cf0b961644005849d07e603b429880e50c7a1c7437c823081cb00442c880ed0b9604dc4aa4011825e02042c880110122198c2978331030232ea008c0110b9e170439684d909fa251c3e889728023172c56b80110b96026e04d89a680230204297812f066219cc072801103a2075c1b6811b0ca10046198852f0ce634ec2e085cb025e164400886510ca617dc2988bf90b06329c2c28b031ae6) (ReplayFast.packedGroup 6 0xc40eb8003059e1a1c32685290662001c3d9861f0bb617740a084f9179e35a2018c03100e6075c734805301460c7c343833b1cf2004401d800708de1d9c33589ab003a35e44f9407380a639a417583090caa18940df811a80a710dc1058d38806301cc3298349006201540fe803b00a501ce01d86251be601540fe8053800e39e4008800308de014a01dc6310f66001c284803b000604540398b4c807701cc6c781fd00061f3c01d4073800e05d2030c4730c7a1c7c35a8061130101ae31881ca80b301640358a0300e32804038800f13f901c63da86cb0b8227fa035c07114ce01aa038c00b00d601646c782091bb2160402683af01cd01ae4fe85cb1405017e001895e80b322dc56a8ab300061eb44c8403999f2333462d8c23051a00e40b5808280a71f3c4b1400f8bd2003a028c051008617042c889df1ace038c4ec40518b961704097805300a227bc4f480e313d5014e4fd89f50d9627da028cb7b09c2382a01ecdaf102e15da01dc21911bd00de0bd8abd199100d62a080c30d7500a615d80b90ca20a7c30b401d90f20074436802910e6000c42888771b1e07f42b38008805321dc436886b09de18f438f86b516f621a40498042803b001c43740198a56024200bc5410255004e3118012801f03ec6c74009800625844f288710f5a27c2003c53b0012001c18a801d0ea2003c0b6863701d201da007c03d000600d401d8007062a00743a8853b0a4a0cac00782ab0efe08ec00c80290a1612a40ce8415083210441c3884901da153465780370112054c5de400f800600f41958b77006a001c18a803b003a14ec29280510a1612a420a8419082203b46ec8caf001e19240d8803701122ef400b403798ba2e7462a8c57187a02b401b400f8376054c0448c2f18ba2e7462b800f18a50146001803d065600d4003831500a21d4404e8053197e02e2029c5ff006b00f429d86a9006a01d432a40518a7614942388477028d00ee0728525007618943ca81790ce500ee00383150a4a14ec61c875101d200d423b803b0f2a31bc0bc80cd033a303c31881e48077188401d81791d3d00ee0038315003a017c3108c0f066a03a400383150a4a14ec28f83530ca600746338161066e005e01a803d000e0c542a6816d01d213da003c7510a761494003801703b205cc3ca851f0c4a03a402880ea802f0394003c0070d5218dc3a880170bfa03aa00bc003000e00ec2b98a6f0d5214ec0b6803d0a4a077c07b80db01aa033c02985d9050a19143108631014200a400b822304b5014e29d852502da03dc1cf80030d5218dc01d803d0ea2190419c80cb0e4617641418053011618bc28584bf079e026a003c087000e14ec32a86530c4a1e540d387510235001e043853b0ca618943ca8e350caa149428d85d90d0a000c0398059007a02ec0ec80dd01aa033c195806b07ca022459d8c591896313c5ce8c2f18ba315c03884630516068c26980068113216c040890c810f06ac01e8087055a0d3a043c03d006a01d631287951c661cc401a40599802036c29d85250ca6195431282a10a3611f402c4073807a14ec292800d00ea036c0398c010caa0a8419e848700b101ce0e6807280eb00f429d852500ea147c28d86250ca638cc6c540758a7601d401e8655006a18943ca8e33060501d623e85ff00b20354001803d09ed01663a8853b08560cfc6d38794807b1d4429d8059007a075417481dd017201762ff8654807b016401e853b003a0c5402e865508da017e255850a80bb0c5402e85ff00b2021c3a88075062a007405c805f0112003446084151bb102263a88059007a11b429d8e79061218943ca814b026a000c03a8315003a022405980c481130df400881f90a16022424e80988113000c26d8d2b0a16243424e8b3b02e223cc2f9899a810f01d418a801d00b200f429d8e790ea2149430880df0612000c312861d00be1e5404c84b51c6a105420c8dd91bba045465780c5002224340644075862a14ec03a84910ca6195415080df01f901d618a803d00b211b402ec4ab0a16007202cc03d0a7639e429280b7014e02d402c831508e212540988477011203da02cc0b50a7614940ed843701ed00f629d852500b200f403a851b086e149429d8059007a01d428d8751065e191430e865301d200d41e582e90bb20b2418a80d3050900f629d875107e601640a9803d068e0cbc73c808706d605dc0ce840109da0172043c52501f2156203ac625097e021c32940598a4a1e543108d60807b124409882b8803715040aa81ea801b0034318852b0c8a128c00d8003058e0b446c68d270671006e32e800d980a006c30d84af0b0216646c781fd02461cbc06b852d0a4a15b42b8845718f60ee4070800d00b200f426f8063016100f603a803c80b30bd4451400d9b1e092c11f85810b32048c34180590006228c26f800c81c3006c39785810b32035c54c85250a5a057c00d861b095e035c2b685810ce21cbc2cc852d08ae15c461b83e100de3184281816517c20fdc68683f91075035e6c786310c8a388c00d85810b321cbc67f401b8b021f2407080d70e361664254801b0bd62c5410f85250af20b4c0e340d781ae03862c08d8f0bc209c407040fb81f60c0a044c515011203f6312811e81e303c407e40ff8382376207ec57f029a38f42cd406780ce1c7a07ac7b9158503b671a8817173e)) (q (ReplayFast.packedGroup 6 0x1400681ae802300442c08a67002e10cc0268d8e802f00040088a670f9216040068d8f009a10e40a284ed0a6200546c781fd00061f3c00489650e1212244ad40158002063a008c01114ce0052008c09300a227f400080170126160431880030022002c6ec8d8f101e38f415f8e2509e1005e04985810c62000c00880010016363c6ec810f03fa38f440782bf1c4a053c009c7cf00c1004600580030bfe004400980150606098c0474015812601444fe4013816e098412f8e71008a371427f8111009e09fa008c0b7014a0034000802309710036005804a800f1f3c4b240018002024c003805907ca00142e8814f034a2bda000c00b0002025400640019a3e001c00285e9156a396400a864f008a150406c8000801b001c3da815502da002c68f800d0a5a001c14381fb0172006c0088e51011a03443208024802305540b680c0801b024c0038023001a0204005801309aa004400c80150006031c00b899c802b14ac2f484a31b3200d41698028801b000c00a8581001a001c00b896501e618f438f8027155d00564ae8013800e00540498013000600344b28017800e174402c40138102004a00ac093000e0054453802a802b02040038aad000e003407f80208023024c003800b00222ad468f8e590bd2193c2a080170266007c05282288023001c533800500d2008c0f2400b8022002c003805e8027000c4c7400b80260044311861d0016005469b802d017e136c10180a9075e197c395889a805b18dc00880070016005402189fc802b002c0098011000e229c00a402b8f06015200ac0150016004c00880070f9e18f438f86b500562a243058058805718f438f86b50b26130a00ac00b0022004c00380231b1e07f410187ce8017002c6c78011000e008c0058015042a188c70d804c802b002c3118e250016004c00e8503020e363c0fe855b1cfd002e0088623002a17a42ed800b0a56128c2168cb5015e0614060400b802a17a4008871b0c6a005431185e90bb61a14015806d0016016c1db83c7170d005631a801503c900ae008800715a5004e008800715620044009800d000e18d4010c0230786053c2e88ac4802700440038ab1002616f400ac011000e008a009c011000e2ab2008c011002618dc02889e7002200540ba80be802b0044009863700a218d4001897f1302003c2e289648027004400a80130c0e18d409440138c6e00440288013000625940078962802705d400880130c7a1c7c35f8015004201c417281fd00aa001430e8e9f066e00b2010c0110c6e014450740138c6e004402881750042188c0018013001e259470280278d7e1ad4261868105c9004e00989fc804318dc008801300a218d41c7801582ea0044033863c80230054009800913da008400887ad00390086008801502ea2aa4010880d0c4618940138aeb0bd2176c21b8123072e158c0df8918804f130c54386250de61ad43718707088e11543e084270a622fec0e14021950e0e741d38dd915c1005631a806d002a170c02c40158c6a01b457980590b8e003c57d40138c46189476686471be500460018966800b0044533801100ae00446c780110412004c0088581009a10b43e48005002a025c00880050b02004c671800300d600ac0264015802a004c0088631000a1604712808f01e2338c001806b020201341ad84f10a0a00842278451004e0c2c1b380ef16ee1a4401c402b8b32004400a8005011e0c0c3268581002638946718449089e114401385410276077409240278082119c2788505006100866ec8010802700140088631002a000c6c780210b020134042820703e6023c15f4005802600440558004802700bc00880331b1e0054001873f0026009c0158aa102be0a54281850b0061004e0088033002a0afc00880331b1e005471e81f10d920d1c009402f802200cc311802f0b32363c67f804c805f00446c7821b0412001431b81d5025a076c3118015000616641d581150eea0574673802e8067004400286370c4600540018ce3069630ac01981d503ba0da41ba837302ba04b401d83ad076a0ebc024811500de142c673802f007a082411a824e807b07740ea852b04e600fc1bb85748077167402381e90ad6017413940338022188c2cc8011000a14ac31b834b18560eb41d7803319c6005400181450a1604542bb803d130a339a019cd8f002100160088005068e19241818e3d1b1d00c603188ee800b00443118015000a00443118e2509e2141401880330c6a1b340da40338022389406a8dd9076a01ba018c623002200cc0188d8f049609241bf403380220054002c0051b1d00c600886231c4a143400886350d9a05d40da4005809a00141cc82be804b063474581908027004c32a4011802a024c008402387ca0162008c01113f9005601181030029008e019801580a6000c00a873d0006014c00a803b00ca022200ac07300a601d402a80310a8600ec0038003004a0054011802700f201fc04f8223023212dc1de80bd087e00443f6407580e601ec03e837080e7014c01885310076001c0018065002211bc31e871f0e4e1afc3858009003a0b9c6bd88e080a714a419880310a8a150c02980731cae19cc08d82eb0ca101ce01880070a86014c19885450a6200ec001846d00e606f403a8121002211bc31e87270e16157400440758a522cc2039c3310d0e0dec3a4831e80a7) (q (ReplayFast.packedGroup 2 0x12000c00113f1001e0008966800b27b4000c001000a13bc05f4005800200140034001800600044b44007800203d4464400581260142000c00d000e0014000800b0006024c0258009001e056c2e68036801f02044b14007802a000c000800f000a363c0fe80130b8a001a002c093000a0692006c0930022) (ReplayFast.packedGroup 0 0x8003000d0006000801d0f5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20406 : (runProg 6 (evenMask 217) (s20406,get4 s20406 0) p20406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s20406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4582 u106 106) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R (R (R Z5563 u29 29) u45 45) u93 93),Z882,Z882⟩,⟨(R u52 Z1834 52),Z6893,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2868⟩,⟨⟨Z267,(R (R Z4839 u76 76) u106 106),Z267,Z267⟩,⟨(R Z1124 u118 118),(R (R Z5716 u63 63) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),(R Z7217 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨Z453,(R Z4989 u124 124),Z453,Z453⟩,⟨Z1340,(R Z5841 u124 124),Z1340,Z1340⟩,⟨Z2261,Z7723,Z2261,Z2261⟩,Z3750⟩,⟨⟨Z692,(R Z5377 u106 106),Z692,Z692⟩,⟨(R Z1658 u128 128),(R Z6554 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 (R u117 Z2538 117) 121),(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4690 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5597 u63 63),Z910,Z910⟩,⟨(R Z1868 u116 116),(R Z6994 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4865 u76 76) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5754 u106 106) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,Z7273,Z2069,Z2069⟩,Z3447⟩,⟨⟨Z503,Z5039,Z503,Z503⟩,⟨Z1393,Z5962,Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z7808,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3860⟩,⟨⟨(R u7 Z722 7),Z5409,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z6741,Z1723,Z1723⟩,Z2613,Z4358⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4748 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5641 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z7078,Z1928,Z1928⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4888 u63 63) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R (R Z5777 u106 106) u124 124),Z1217,Z1217⟩,⟨(R (R Z2131 u106 106) u107 107),Z7407,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3566⟩,⟨⟨Z561,(R (R (R Z5234 u29 29) u63 63) u93 93),Z561,Z561⟩,⟨Z1584,(R u61 Z6075 61),Z1584,Z1584⟩,Z2437,(R Z3986 u76 76)⟩,⟨⟨Z770,(R (R (R Z5520 u29 29) u63 63) u93 93),Z770,Z770⟩,⟨Z1765,(R Z6783 u28 28),Z1765,Z1765⟩,(R u52 Z2668 52),(R (R Z4412 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4808 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5674 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),Z7145,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R u1 Z389 1),Z4946,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5805 u107 107) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z7527 u28 28),Z2245,Z2245⟩,Z3663⟩,⟨⟨(R Z651 u93 93),(R (R Z5333 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u61 Z6219 61),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2480 u46 46) u64 64),Z4058⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z5542 u29 29) u93 93) u106 106) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),(R Z6844 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4509 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R (R Z5569 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u52 Z1838 52),Z6910,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 Z2884 52)⟩,⟨⟨Z287,(R (R Z4847 u76 76) u124 124),Z287,Z287⟩,⟨(R Z1128 u118 118),(R Z5726 u45 45),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2044,Z7223,Z2044,Z2044⟩,Z3424⟩,⟨⟨Z459,Z5009,Z459,Z459⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5850 u124 124),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R Z7744 u28 28),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124)⟩,Z3760⟩,⟨⟨Z700,(R Z5384 u107 107),Z700,Z700⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4706 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5607 u63 63),Z932,Z932⟩,⟨(R Z1893 u45 45),Z7038,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4869 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2073,(R Z7297 u28 28),Z2073,Z2073⟩,Z3471⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5044,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1431 84),(R u61 Z5987 61),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),Z7824,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3864⟩,⟨⟨(R u71 Z736 71),(R (R Z5417 u63 63) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,Z6749,Z1739,Z1739⟩,Z2632,(R (R Z4376 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4774 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5650 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,Z7104,Z1951,Z1951⟩,Z3255⟩,⟨⟨(R u7 Z343 7),(R (R Z4893 u63 63) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R (R Z5782 u63 63) u106 106),Z1222,Z1222⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z7420,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3572⟩,⟨⟨(R Z572 u28 28),(R (R Z5275 u106 106) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1589,Z6134,Z1589,Z1589⟩,(R Z2449 u107 107),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨Z777,(R (R (R Z5524 u29 29) u45 45) u93 93),Z777,Z777⟩,⟨Z1779,Z6802,Z1779,Z1779⟩,(R u52 Z2674 52),(R (R (R Z4420 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R Z5691 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z7153,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337⟩,⟨⟨(R u65 Z418 65),(R Z4951 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5810 u63 63) u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2249,(R Z7593 u28 28),Z2249,Z2249⟩,Z3692⟩,⟨⟨Z657,(R (R (R Z5339 u29 29) u63 63) u93 93),Z657,Z657⟩,⟨Z1635,Z6314,Z1635,Z1635⟩,Z2487,(R Z4082 u106 106)⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5546 u29 29) u93 93) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,Z6858,Z1820,Z1820⟩,(R u117 Z2853 117),(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4630 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5575 u29 29) u93 93) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1849,(R Z6936 u28 28),Z1849,Z1849⟩,Z2914⟩,⟨⟨Z293,(R Z4856 u76 76),Z293,Z293⟩,⟨(R u7 Z1141 7),Z5738,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z7250 u28 28),Z2055,Z2055⟩,Z3430⟩,⟨⟨(R Z487 u76 76),(R Z5018 u106 106),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1375,(R Z5855 u124 124),Z1375,Z1375⟩,⟨Z2323,(R Z7759 u28 28),Z2323,Z2323⟩,Z3800⟩,⟨⟨Z704,(R (R Z5396 u45 45) u63 63),Z704,Z704⟩,⟨(R u65 Z1698 65),(R Z6721 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4730 u63 63) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5622 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1903 117),Z7046,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R (R (R Z5766 u45 45) u106 106) u124 124),Z1197,Z1197⟩,⟨Z2077,Z7325,Z2077,Z2077⟩,Z3501⟩,⟨⟨Z547,(R Z5055 u63 63),Z547,Z547⟩,⟨(R u126 Z1542 126),Z6002,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2401,Z3881⟩,⟨⟨(R u71 Z745 71),Z5440,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,Z6755,Z1751,Z1751⟩,Z2658,(R (R (R Z4388 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4785 u29 29) u76 76) u93 93),Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5663 u106 106) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,Z7124,Z1957,Z1957⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z4901 u76 76) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R (R Z5790 u45 45) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z7461,Z2198,Z2198⟩,Z3616⟩,⟨⟨Z626,Z5304,Z626,Z626⟩,⟨(R Z1601 u93 93),(R u61 Z6175 61),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2453 u107 107),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z787,(R (R Z5529 u29 29) u93 93),Z787,Z787⟩,⟨Z1790,Z6815,Z1790,Z1790⟩,(R u52 Z2683 52),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5696 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z7163,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z4972 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5825 u45 45),Z1325,Z1325⟩,⟨Z2253,Z7639,Z2253,Z2253⟩,Z3708⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5351 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1643,(R u61 Z6347 61),Z1643,Z1643⟩,Z2495,Z4111⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1824 52),Z6865,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2858,(R Z4549 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1862,Z6964,Z1862,Z1862⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z297,(R (R (R Z4860 u45 45) u76 76) u106 106),Z297,Z297⟩,⟨(R u7 Z1149 7),(R Z5745 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z7258,Z2061,Z2061⟩,Z3441⟩,⟨⟨(R Z491 u106 106),(R (R Z5027 u107 107) u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1389,(R Z5866 u124 124),Z1389,Z1389⟩,⟨Z2339,Z7778,Z2339,Z2339⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5402 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6733,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2607 u116 116) u118 118),(R (R Z4314 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4737 u29 29) u76 76) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z5635,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1914 117),Z7064,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z333 71),(R Z4883 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R Z5771 u106 106),Z1210,Z1210⟩,⟨Z2081,(R Z7358 u28 28),Z2081,Z2081⟩,Z3545⟩,⟨⟨Z553,Z5209,Z553,Z553⟩,⟨(R Z1547 u93 93),(R u61 Z6019 61),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2429,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u106 106),(R Z6769 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2662 u116 116),(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4796 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5669 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1971 u118 118),(R Z7132 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3317⟩,⟨⟨(R u71 Z367 71),Z4932,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R (R Z5800 u107 107) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2213 u41 41) u59 59),Z7470,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3642⟩,⟨⟨(R Z646 u93 93),(R (R Z5328 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1605 u93 93),(R u61 (R Z6195 u28 28) 61),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2472,(R Z4030 u76 76)⟩,⟨⟨Z799,(R (R Z5537 u29 29) u93 93),Z799,Z799⟩,⟨Z1797,(R Z6840 u28 28),Z1797,Z1797⟩,(R u117 Z2761 117),Z4490⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4825 u29 29) u63 63) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R Z5701 u63 63),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z7195,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3373⟩,⟨⟨Z436,(R (R (R Z4978 u29 29) u63 63) u93 93),Z436,Z436⟩,⟨Z1336,(R (R Z5831 u45 45) u63 63),Z1336,Z1336⟩,⟨Z2257,(R Z7693 u28 28),Z2257,Z2257⟩,Z3716⟩,⟨⟨Z684,Z5368,Z684,Z684⟩,⟨(R Z1654 u128 128),(R u61 (R Z6455 u28 28) 61),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2504 u128 128),Z4234⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1828 52),Z6875,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u117 Z2863 117),(R Z4562 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4586 u63 63) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5564 u29 29) u45 45) u93 93) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1835 52),Z6895,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2869⟩,⟨⟨Z268,(R (R Z4840 u76 76) u107 107),Z268,Z268⟩,⟨(R Z1125 u118 118),(R Z5720 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),Z7219,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨Z454,(R Z4990 u63 63),Z454,Z454⟩,⟨Z1341,Z5844,Z1341,Z1341⟩,⟨Z2262,Z7729,Z2262,Z2262⟩,Z3756⟩,⟨⟨Z693,(R Z5379 u106 106),Z693,Z693⟩,⟨(R u1 Z1663 1),(R u61 (R Z6555 u28 28) 61),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z4262⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4698,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z5602,Z915,Z915⟩,⟨(R Z1869 u116 116),(R Z6997 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5755 u106 106) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,Z7274,Z2070,Z2070⟩,Z3452⟩,⟨⟨Z514,(R Z5040 u124 124),Z514,Z514⟩,⟨Z1421,(R u61 Z5963 61),Z1421,Z1421⟩,⟨(R Z2347 u125 125),Z7809,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3861⟩,⟨⟨(R u7 Z723 7),(R Z5410 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z6743,Z1724,Z1724⟩,(R u52 Z2619 52),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5644,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z7079,Z1931,Z1931⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z339 7),(R Z4889 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R (R Z5778 u63 63) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7413 u28 28),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3568⟩,⟨⟨Z564,Z5242,Z564,Z564⟩,⟨Z1585,Z6102,Z1585,Z1585⟩,Z2441,(R Z3988 u76 76)⟩,⟨⟨Z771,(R (R Z5521 u29 29) u93 93),Z771,Z771⟩,⟨Z1767,Z6786,Z1767,Z1767⟩,(R u52 Z2669 52),(R (R (R Z4414 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4810 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1062 117),(R Z5677 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),Z7146,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),Z4947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R (R Z5806 u63 63) u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,Z7547,Z2246,Z2246⟩,Z3675⟩,⟨⟨Z652,(R (R Z5334 u29 29) u93 93),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6266,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2481,Z4060⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z5543 u29 29) u45 45) u93 93) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),(R Z6845 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u117 Z2771 117) u125 125),(R Z4510 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4614 u107 107) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z5571 u29 29) u63 63) u93 93),Z895,Z895⟩,⟨Z1845,(R Z6922 u28 28),Z1845,Z1845⟩,(R u52 Z2885 52)⟩,⟨⟨Z288,(R (R Z4848 u63 63) u76 76),Z288,Z288⟩,⟨(R u7 Z1132 7),Z5733,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z7224,Z2047,Z2047⟩,Z3425⟩,⟨⟨Z460,(R Z5011 u63 63),Z460,Z460⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5851 u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R Z7749 u28 28),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124)⟩,Z3762⟩,⟨⟨Z701,(R Z5385 u107 107),Z701,Z701⟩,⟨(R u65 Z1692 65),(R u61 Z6639 61),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4722 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5615 u106 106) u124 124),Z935,Z935⟩,⟨(R (R Z1897 u45 45) u53 53),Z7039,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4870 u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,Z7300,Z2074,Z2074⟩,Z3472⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5046 u63 63),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5990 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u126 Z2388 126),Z7827,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R (R Z5425 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,Z6751,Z1741,Z1741⟩,Z2651,(R (R (R Z4382 u29 29) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4778 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R Z5651 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1952,(R Z7108 u28 28),Z1952,Z1952⟩,Z3256⟩,⟨⟨(R u7 Z344 7),(R Z4895 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,(R (R Z5786 u106 106) u124 124),Z1223,Z1223⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7446 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3579⟩,⟨⟨Z599,(R Z5280 u107 107),Z599,Z599⟩,⟨Z1597,(R u61 Z6143 61),Z1597,Z1597⟩,(R Z2450 u107 107),(R Z3998 u76 76)⟩,⟨⟨Z779,(R (R Z5525 u29 29) u93 93),Z779,Z779⟩,⟨Z1782,(R Z6808 u28 28),Z1782,Z1782⟩,(R u52 Z2677 52),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z4816 u29 29) u76 76) u93 93) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,(R Z5692 u63 63),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7154,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R (R Z4967 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5814 u107 107) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2250,Z7613,Z2250,Z2250⟩,Z3694⟩,⟨⟨Z663,Z5340,Z663,Z663⟩,⟨Z1637,(R u61 Z6323 61),Z1637,Z1637⟩,Z2489,(R Z4084 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1821 52),Z6859,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u117 Z2854 117),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1851,Z6939,Z1851,Z1851⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z294,(R (R Z4857 u76 76) u124 124),Z294,Z294⟩,⟨(R u7 Z1143 7),Z5740,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z7252 u28 28),Z2057,Z2057⟩,Z3433⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5019 u106 106) u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1377,(R Z5856 u63 63),Z1377,Z1377⟩,⟨Z2330,(R Z7763 u28 28),Z2330,Z2330⟩,Z3823⟩,⟨⟨Z705,Z5397,Z705,Z705⟩,⟨(R u65 Z1700 65),Z6724,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2576 52),(R Z4309 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4732 u63 63) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R (R Z5631 u45 45) u63 63),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),Z7049,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4875 u63 63) u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5767 u45 45) u63 63) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2078,Z7329,Z2078,Z2078⟩,Z3505⟩,⟨⟨Z548,(R (R Z5056 u63 63) u124 124),Z548,Z548⟩,⟨(R u126 Z1544 126),(R u61 Z6003 61),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2408,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5496,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,Z6757,Z1754,Z1754⟩,Z2659,(R (R (R Z4390 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4787 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5665 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1961,(R Z7128 u28 28),Z1961,Z1961⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z4902 u63 63) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5794 u45 45) u107 107) u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z7463,Z2207,Z2207⟩,Z3618⟩,⟨⟨Z629,(R Z5306 u63 63),Z629,Z629⟩,⟨(R Z1602 u93 93),Z6182,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2454,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z788,(R (R (R Z5530 u29 29) u93 93) u124 124),Z788,Z788⟩,⟨Z1791,Z6825,Z1791,Z1791⟩,(R u52 (R Z2692 u20 20) 52),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z5697 u63 63),Z1104,Z1104⟩,⟨(R u71 Z2010 71),Z7181,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R (R Z4973 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,(R (R Z5826 u45 45) u124 124),Z1326,Z1326⟩,⟨Z2254,(R Z7648 u28 28),Z2254,Z2254⟩,Z3712⟩,⟨⟨Z679,Z5358,Z679,Z679⟩,⟨Z1644,Z6350,Z1644,Z1644⟩,Z2498,(R Z4114 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6866,Z1825,Z1825⟩,Z2859,(R Z4551 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5584 u29 29) u93 93) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1865 u116 116),Z6968,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z298,(R (R Z4861 u76 76) u106 106),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5746 u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,Z7265,Z2062,Z2062⟩,Z3443⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5028 u63 63) u107 107),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5868 u63 63) u124 124),Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z7798,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3854⟩,⟨⟨(R u7 Z714 7),Z5403,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,(R (R Z2608 u116 116) u118 118),(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4739 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5637 u63 63),Z969,Z969⟩,⟨Z1919,Z7069,Z1919,Z1919⟩,(R (R Z3069 u107 107) u124 124)⟩,⟨⟨Z334,(R Z4884 u76 76),Z334,Z334⟩,⟨Z1212,(R (R Z5772 u106 106) u124 124),Z1212,Z1212⟩,⟨Z2082,Z7370,Z2082,Z2082⟩,Z3546⟩,⟨⟨Z555,(R (R Z5223 u29 29) u93 93),Z555,Z555⟩,⟨Z1553,(R u61 Z6031 61),Z1553,Z1553⟩,Z2430,(R Z3974 u76 76)⟩,⟨⟨Z754,(R (R Z5515 u29 29) u93 93),Z754,Z754⟩,⟨(R Z1762 u106 106),Z6772,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2663 u116 116),(R (R Z4400 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4797 u76 76) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5670 u106 106) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1974 u118 118),(R Z7133 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4935 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5801 u63 63) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z7471,Z2242,Z2242⟩,Z3644⟩,⟨⟨Z647,(R (R Z5329 u29 29) u93 93),Z647,Z647⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,(R (R Z2475 u46 46) u64 64),(R Z4038 u76 76)⟩,⟨⟨Z800,(R (R Z5539 u29 29) u93 93),Z800,Z800⟩,⟨(R Z1813 u107 107),(R Z6841 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4832 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R Z5705 u124 124),Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z7198,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375⟩,⟨⟨Z440,Z4985,Z440,Z440⟩,⟨Z1337,(R (R Z5835 u45 45) u124 124),Z1337,Z1337⟩,⟨Z2258,Z7698,Z2258,Z2258⟩,Z3718⟩,⟨⟨Z689,Z5370,Z689,Z689⟩,⟨(R Z1655 u128 128),(R u61 (R Z6495 u28 28) 61),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2505 u128 128),(R Z4246 u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1830 52),Z6878,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u117 Z2864 117),(R Z4566 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4590 u45 45) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z6896,Z1836,Z1836⟩,Z2876⟩,⟨⟨Z269,(R Z4842 u76 76),Z269,Z269⟩,⟨(R Z1126 u118 118),(R Z5722 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,Z7220,Z2030,Z2030⟩,Z3388⟩,⟨⟨Z455,(R Z5001 u63 63),Z455,Z455⟩,⟨Z1358,(R Z5845 u124 124),Z1358,Z1358⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z7737 u28 28),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3757⟩,⟨⟨Z696,(R (R Z5380 u106 106) u124 124),Z696,Z696⟩,⟨(R u1 Z1666 1),Z6602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z4266⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4702 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5603,Z917,Z917⟩,⟨(R Z1870 u116 116),Z7017,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4867 u63 63) u76 76) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5756 u106 106) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z7275,Z2071,Z2071⟩,Z3454⟩,⟨⟨Z515,(R Z5041 u63 63),Z515,Z515⟩,⟨(R u84 Z1422 84),(R u61 Z5971 61),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),Z7819,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3862⟩,⟨⟨(R u7 Z725 7),(R Z5411 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z6744,Z1726,Z1726⟩,(R u52 Z2620 52),(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4750 u63 63) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R Z5645 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z7100,Z1937,Z1937⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4891 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R Z5780 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z7416,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R Z569 u28 28),(R Z5245 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1586,Z6110,Z1586,Z1586⟩,Z2443,(R Z3990 u76 76)⟩,⟨⟨Z774,(R (R (R Z5522 u29 29) u93 93) u106 106),Z774,Z774⟩,⟨Z1770,Z6789,Z1770,Z1770⟩,(R u52 Z2671 52),(R (R (R Z4416 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z4811 u76 76) u124 124),Z163,Z163⟩,⟨(R Z1070 u93 93),(R (R Z5678 u107 107) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z7147,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z4949,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5808 u107 107),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2247,Z7548,Z2247,Z2247⟩,Z3689⟩,⟨⟨Z653,(R (R Z5337 u29 29) u93 93),Z653,Z653⟩,⟨Z1633,Z6298,Z1633,Z1633⟩,Z2482,Z4062⟩,⟨⟨Z808,(R (R (R Z5544 u29 29) u93 93) u106 106),Z808,Z808⟩,⟨Z1818,Z6852,Z1818,Z1818⟩,(R Z2848 u53 53),(R Z4511 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4616 u107 107) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z5572 u29 29) u93 93),Z897,Z897⟩,⟨Z1846,Z6925,Z1846,Z1846⟩,(R u52 Z2897 52)⟩,⟨⟨Z291,(R Z4853 u76 76),Z291,Z291⟩,⟨(R u7 Z1135 7),Z5735,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z7244,Z2052,Z2052⟩,Z3427⟩,⟨⟨Z472,(R Z5015 u106 106),Z472,Z472⟩,⟨Z1372,(R (R Z5852 u63 63) u124 124),Z1372,Z1372⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z7750 u28 28),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,Z3763⟩,⟨⟨Z702,(R Z5387 u107 107),Z702,Z702⟩,⟨(R u65 Z1694 65),(R u61 Z6659 61),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4724 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R (R Z5616 u63 63) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1900 117),Z7040,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4871 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z5762 u45 45) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2075,Z7303,Z2075,Z2075⟩,Z3489⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5048,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1539 126),Z5994,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2390 126),Z7829,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3868⟩,⟨⟨(R u71 Z740 71),(R (R Z5428 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6752,Z1744,Z1744⟩,Z2652,(R (R (R Z4384 u29 29) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4782 u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z5658,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z7114,Z1954,Z1954⟩,Z3257⟩,⟨⟨(R u71 Z361 71),(R (R Z4896 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R (R Z5787 u63 63) u106 106),Z1224,Z1224⟩,⟨Z2194,(R Z7449 u28 28),Z2194,Z2194⟩,Z3611⟩,⟨⟨(R Z621 u45 45),Z5293,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1598,(R u61 Z6155 61),Z1598,Z1598⟩,Z2451,(R Z4002 u76 76)⟩,⟨⟨Z780,(R (R Z5526 u29 29) u93 93),Z780,Z780⟩,⟨Z1787,Z6811,Z1787,Z1787⟩,(R u52 Z2678 52),(R Z4466 u63 63)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z5693,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z7155,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4969 u29 29) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R (R Z5815 u63 63) u107 107),Z1317,Z1317⟩,⟨Z2251,Z7614,Z2251,Z2251⟩,Z3696⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5347,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,Z6334,Z1638,Z1638⟩,Z2491,(R Z4086 u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5549 u29 29) u93 93) u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,(R u117 Z2855 117),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z5578 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1855,Z6942,Z1855,Z1855⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z295,(R (R Z4858 u63 63) u76 76),Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5741 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R Z7253 u28 28),Z2058,Z2058⟩,Z3437⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z5020 u63 63) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1386,(R Z5860 u124 124),Z1386,Z1386⟩,⟨Z2332,(R Z7765 u28 28),Z2332,Z2332⟩,Z3824⟩,⟨⟨(R u7 Z707 7),Z5398,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z6727,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4734 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z944 84),Z5632,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1909 117),Z7050,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4877 u45 45) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5768 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2079,Z7336,Z2079,Z2079⟩,Z3517⟩,⟨⟨Z550,(R Z5198 u106 106),Z550,Z550⟩,⟨(R u126 Z1545 126),Z6014,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2425 u45 45) u63 63),(R (R Z3919 u29 29) u93 93)⟩,⟨⟨(R u71 Z748 71),Z5500,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6760,Z1757,Z1757⟩,(R Z2660 u116 116),(R (R (R Z4392 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4793 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5666 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1963,(R Z7129 u28 28),Z1963,Z1963⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4921,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1228,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1228,Z1228⟩,⟨(R (R Z2210 u41 41) u59 59),Z7464,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3619⟩,⟨⟨Z632,(R Z5311 u63 63),Z632,Z632⟩,⟨(R Z1603 u93 93),(R u61 Z6183 61),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2461,(R Z4022 u76 76)⟩,⟨⟨Z794,(R (R (R Z5531 u29 29) u63 63) u93 93),Z794,Z794⟩,⟨Z1792,Z6832,Z1792,Z1792⟩,(R u117 Z2757 117),(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5699,Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z7189,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R Z4976 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R (R Z5827 u45 45) u63 63),Z1328,Z1328⟩,⟨Z2255,Z7668,Z2255,Z2255⟩,Z3713⟩,⟨⟨Z681,Z5360,Z681,Z681⟩,⟨Z1646,(R u61 (R Z6363 u28 28) 61),Z1646,Z1646⟩,(R Z2501 u128 128),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5554 u29 29) u93 93) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1826 52),Z6870,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2860,(R (R Z4554 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4686 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R (R Z5585 u29 29) u63 63) u93 93),Z907,Z907⟩,⟨Z1866,Z6978,Z1866,Z1866⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4862 u76 76) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5750 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z7267,Z2067,Z2067⟩,Z3445⟩,⟨⟨Z493,Z5036,Z493,Z493⟩,⟨Z1391,(R (R Z5872 u63 63) u124 124),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z7799,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3858⟩,⟨⟨(R u7 Z716 7),Z5405,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z6738 u28 28),Z1712,Z1712⟩,(R Z2611 u118 118),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),Z5638,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R Z7072 u28 28),Z1924,Z1924⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4886 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5774 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),Z7377,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3563⟩,⟨⟨Z557,(R (R Z5229 u29 29) u93 93),Z557,Z557⟩,⟨Z1559,(R u61 Z6047 61),Z1559,Z1559⟩,Z2431,(R Z3976 u76 76)⟩,⟨⟨Z758,(R (R Z5516 u29 29) u93 93),Z758,Z758⟩,⟨(R Z1763 u106 106),Z6775,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2664 u116 116),(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4798 u63 63) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5671 u63 63) u106 106),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1975 u118 118),(R Z7134 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),(R Z4936 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R Z5802 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z7508,Z2243,Z2243⟩,Z3645⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5330 u29 29) u93 93) u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1614,Z6206,Z1614,Z1614⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z804,(R (R (R Z5540 u29 29) u93 93) u124 124),Z804,Z804⟩,⟨Z1814,(R Z6842 u28 28),Z1814,Z1814⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4502⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4835 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5714 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z7199,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨Z444,Z4986,Z444,Z444⟩,⟨Z1338,(R (R Z5836 u45 45) u63 63),Z1338,Z1338⟩,⟨Z2259,Z7713,Z2259,Z2259⟩,Z3722⟩,⟨⟨Z690,(R Z5372 u63 63),Z690,Z690⟩,⟨(R Z1656 u128 128),(R u61 Z6519 61),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R Z2506 u128 128),Z4254⟩,⟨⟨Z864,(R (R (R Z5560 u29 29) u45 45) u93 93),Z864,Z864⟩,⟨(R u52 Z1832 52),Z6880,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u117 Z2865 117),(R Z4570 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4594 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R (R Z5566 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1837 52),Z6897,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2878⟩,⟨⟨Z285,(R Z4844 u76 76),Z285,Z285⟩,⟨(R Z1127 u118 118),(R (R Z5723 u107 107) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2041,Z7222,Z2041,Z2041⟩,Z3422⟩,⟨⟨Z456,Z5007,Z456,Z456⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5846 u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7741 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3759⟩,⟨⟨Z699,(R (R Z5381 u63 63) u106 106),Z699,Z699⟩,⟨(R u1 Z1672 1),(R u61 Z6603 61),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u117 Z2544 117) 121),Z4272⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4704 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,(R Z5606 u124 124),Z928,Z928⟩,⟨Z1871,Z7018,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5758 u106 106) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2072,Z7287,Z2072,Z2072⟩,Z3470⟩,⟨⟨Z531,Z5042,Z531,Z531⟩,⟨(R u84 Z1425 84),Z5978,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2382 126),Z7823,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3863⟩,⟨⟨(R u71 Z733 71),(R Z5416 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,Z6745,Z1729,Z1729⟩,(R u52 Z2623 52),(R (R Z4374 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4768 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R Z5646 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7103,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3254⟩,⟨⟨(R u7 Z341 7),(R (R Z4892 u76 76) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R (R Z5781 u106 106) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2160 u41 41) u58 58),Z7419,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3570⟩,⟨⟨(R Z571 u28 28),Z5253,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1588,(R u61 Z6111 61),Z1588,Z1588⟩,(R Z2448 u107 107),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨Z775,(R (R (R Z5523 u29 29) u93 93) u107 107),Z775,Z775⟩,⟨Z1773,Z6790,Z1773,Z1773⟩,(R u52 Z2672 52),(R (R (R Z4418 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4814 u29 29) u76 76) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z5679 u63 63) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335⟩,⟨⟨(R u65 Z415 65),(R Z4950 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5809 u107 107) u124 124),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z7549,Z2248,Z2248⟩,Z3691⟩,⟨⟨Z654,(R (R (R Z5338 u29 29) u93 93) u124 124),Z654,Z654⟩,⟨Z1634,(R u61 (R Z6311 u28 28) 61),Z1634,Z1634⟩,Z2485,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5545 u29 29) u93 93) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,(R u117 Z2852 117),(R Z4514 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4618 u63 63) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z5574 u29 29) u93 93),Z899,Z899⟩,⟨Z1848,Z6928,Z1848,Z1848⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z292,(R Z4854 u76 76),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5737 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R Z7249 u28 28),Z2053,Z2053⟩,Z3428⟩,⟨⟨Z483,(R Z5016 u106 106),Z483,Z483⟩,⟨Z1373,Z5854,Z1373,Z1373⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7751 u28 28),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3780⟩,⟨⟨Z703,(R Z5391 u45 45),Z703,Z703⟩,⟨(R u65 Z1695 65),(R u61 Z6675 61),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u117 Z2551 117) 121),Z4294⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4726 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5620 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R Z7043 u28 28),Z1902,Z1902⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z328 71),(R (R Z4873 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5765 u45 45) u106 106),Z1182,Z1182⟩,⟨Z2076,Z7313,Z2076,Z2076⟩,Z3498⟩,⟨⟨(R Z545 u107 107),(R Z5050 u63 63),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),Z5998,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z7845,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5430 u29 29) u63 63) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R Z6754 u28 28),Z1750,Z1750⟩,Z2656,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u63 63) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z5661 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1955,(R Z7118 u28 28),Z1955,Z1955⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4897 u63 63) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5788 u63 63) u106 106) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,(R Z7450 u28 28),Z2196,Z2196⟩,Z3613⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5297 u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R Z1600 u93 93),Z6174,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2452 u107 107),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z782,(R (R Z5527 u29 29) u93 93),Z782,Z782⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,(R u52 Z2680 52),Z4470⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R (R Z4818 u29 29) u45 45) u76 76) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,Z5695,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z7158,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4971 u29 29) u45 45) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z5823 u45 45),Z1322,Z1322⟩,⟨Z2252,Z7615,Z2252,Z2252⟩,Z3707⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5349,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1640,(R u61 Z6335 61),Z1640,Z1640⟩,Z2493,Z4102⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5550 u29 29) u63 63) u93 93) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z6864,Z1823,Z1823⟩,Z2856,(R Z4546 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4666 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5579 u29 29) u93 93) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1857,Z6955,Z1857,Z1857⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z296,(R (R (R Z4859 u76 76) u106 106) u107 107),Z296,Z296⟩,⟨(R u7 Z1148 7),Z5744,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,(R Z7254 u28 28),Z2059,Z2059⟩,Z3439⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5026 u107 107),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5862 u63 63) u124 124),Z1388,Z1388⟩,⟨Z2336,Z7777,Z2336,Z2336⟩,Z3829⟩,⟨⟨(R u7 Z710 7),Z5400,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596,(R Z4311 u63 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4735 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z5633,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1911 117),(R Z7058 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4882 u45 45) u63 63) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R Z5769 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2080,(R Z7355 u28 28),Z2080,Z2080⟩,Z3521⟩,⟨⟨Z551,(R Z5207 u63 63),Z551,Z551⟩,⟨(R u126 Z1546 126),(R u61 Z6015 61),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2426 u63 63),(R Z3935 u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z5509 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1759 u106 106),Z6761,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2661 u116 116),(R (R Z4394 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4794 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5667 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1968,(R Z7130 u28 28),Z1968,Z1968⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z366 71),(R Z4927 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5799 u107 107),Z1232,Z1232⟩,⟨(R (R Z2212 u41 41) u59 59),Z7465,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3620⟩,⟨⟨Z638,Z5324,Z638,Z638⟩,⟨Z1604,(R Z6194 u28 28),Z1604,Z1604⟩,Z2463,(R Z4026 u76 76)⟩,⟨⟨Z798,(R (R Z5536 u29 29) u93 93),Z798,Z798⟩,⟨Z1794,Z6835,Z1794,Z1794⟩,(R u117 Z2758 117),Z4486⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4824 u29 29) u76 76) u93 93) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5700 u124 124),Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R Z7192 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3372⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4977 u29 29) u93 93) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R Z5829 u45 45),Z1331,Z1331⟩,⟨Z2256,Z7669,Z2256,Z2256⟩,Z3715⟩,⟨⟨Z683,(R Z5362 u63 63),Z683,Z683⟩,⟨Z1649,(R u61 (R Z6411 u28 28) 61),Z1649,Z1649⟩,(R Z2503 u128 128),(R Z4218 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5556 u29 29) u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z6874,Z1827,Z1827⟩,(R u117 Z2862 117),(R (R Z4558 u45 45) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4688 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R (R (R Z5586 u29 29) u63 63) u93 93) u124 124),Z908,Z908⟩,⟨(R Z1867 u116 116),Z6988,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4863 u76 76) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2068,Z7269,Z2068,Z2068⟩,Z3446⟩,⟨⟨Z497,Z5037,Z497,Z497⟩,⟨Z1392,Z5958,Z1392,Z1392⟩,⟨(R Z2345 u125 125),Z7800,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R Z5407 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z6740,Z1717,Z1717⟩,(R (R Z2612 u116 116) u118 118),Z4346⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4746 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),Z5640,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,Z7075,Z1925,Z1925⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4887 u76 76) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),(R Z5776 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),Z7378,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564⟩,⟨⟨Z559,(R (R (R Z5233 u29 29) u93 93) u124 124),Z559,Z559⟩,⟨(R (R Z1579 u29 29) u63 63),(R u61 (R Z6063 u28 28) 61),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,Z2435,(R Z3982 u76 76)⟩,⟨⟨Z764,(R (R Z5518 u29 29) u93 93),Z764,Z764⟩,⟨(R Z1764 u106 106),Z6780,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u52 Z2667 52),(R (R Z4409 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4807 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5673 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1976 u118 118),Z7141,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3321⟩,⟨⟨(R u71 Z370 71),(R (R Z4938 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5804 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,Z7518,Z2244,Z2244⟩,Z3649⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5332 u29 29) u45 45) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6210,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2479 u64 64),(R (R Z4046 u63 63) u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5541 u29 29) u63 63) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),(R Z6843 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4837 u63 63) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R Z5715 u106 106) u124 124),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z7202,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨Z452,Z4988,Z452,Z452⟩,⟨Z1339,Z5840,Z1339,Z1339⟩,⟨Z2260,Z7714,Z2260,Z2260⟩,Z3724⟩,⟨⟨Z691,(R Z5376 u106 106),Z691,Z691⟩,⟨(R Z1657 u128 128),(R u61 (R Z6535 u28 28) 61),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2535 121),(R (R Z4258 u29 29) u93 93)⟩,⟨⟨Z869,(R (R (R Z5561 u29 29) u45 45) u93 93),Z869,Z869⟩,⟨Z1833,(R Z6891 u28 28),Z1833,Z1833⟩,(R u117 Z2866 117),(R Z4578 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20406 ok20406)
