import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25100 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9371765728147973521432) (lf 155653) (lf 155653)) (node (lf 725166411895472272) (lf 9371900852629469298742) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 663621) (lf 7305649318299359805448) (lf 663621) (lf 663621)) (lf 3252619)) (node (node (lf 42334217805837) (lf 6863008536317934354460) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 954875276826345536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981901281160872082) (lf 891789697402585100) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 8486340038001930223660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 7231979445490303877146) (lf 15504007363) (lf 15504007363)) (lf 3539313)) (node (node (lf 85232590831888008332066826) (lf 112162266251316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8855491120846208843872) (lf 35738356244535) (lf 35738356244535)) (node (lf 8855513644349823500462) (lf 891820490707484740) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 12482723851))) (node (node (node (lf 1597579) (lf 8043735262827291246616) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8634085132875273601078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 7231979435594699227144) (lf 129207314800843) (lf 129207314800843)) (lf 3195149)) (node (node (lf 385055) (lf 1144000075715313692) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 17046683712) (lf 11611234469) (lf 11611234469)) (node (lf 8120868889) (lf 6493974571253223391252) (lf 8120868889) (lf 8120868889)) (lf 3473723)) (node (node (lf 99516071190661) (lf 8486457131592242069548) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148056213) (lf 9150666041026793046100) (lf 12148056213) (lf 12148056213)) (node (lf 16040911047) (lf 7305766425083811184672) (lf 16040911047) (lf 16040911047)) (lf 3473789)) (node (node (lf 1279039888305635348) (lf 128654940913716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019321196298398) (lf 9372063014101892137072) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 974899) (lf 999903577189777470) (lf 974899) (lf 974899)) (lf 1117009265149542484))) (node (node (node (lf 11074084997) (lf 1008889886126374936) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 102261292793914) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758972100) (lf 5682272791614206427148) (lf 13758972100) (lf 13758972100)) (lf 3211543)) (node (node (lf 7600842271574581133446) (lf 8265123215508996046876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1144040757645852736) (lf 11879702699) (lf 11879702699)) (node (lf 120410617757850) (lf 6493974572352735019030) (lf 120410617757850) (lf 120410617757850)) (lf 3375445)) (node (node (lf 100615985504407) (lf 8855419034664868462636) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 15704342628) (lf 12416639157) (lf 12416639157)) (node (lf 131407411962059) (lf 7305766427282834440228) (lf 131407411962059) (lf 131407411962059)) (lf 1080947480969019403)) (node (node (lf 4228128799) (lf 9150620987438333214772) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 5534689829625983565832) (lf 14161600707) (lf 14161600707)) (lf 8523817079) (lf 1080987063388209159))) (node (node (node (lf 1368199) (lf 774704902110019612) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 126456320278586) (lf 1351817) (lf 1351817)) (node (lf 14966972615) (lf 7231844329804901122060) (lf 14966972615) (lf 14966972615)) (lf 3277089)) (node (node (lf 11879456905) (lf 9372062967922403770396) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 8486511192379956658252) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338129) (lf 999900282413105174) (lf 6510338129) (lf 6510338129)) (lf 3457381)) (node (node (lf 2214797321) (lf 6863008549512073887796) (lf 2214797321) (lf 2214797321)) (node (lf 12819325107) (lf 8855446081551400173658) (lf 12819325107) (lf 12819325107)) (node (lf 132507192090855) (lf 101166478917674) (lf 132507192090855) (lf 132507192090855)) (lf 1144008871808172043)) (node (node (lf 14966579351) (lf 100062269538358) (lf 14966579351) (lf 14966579351)) (node (lf 112163408068740) (lf 7231799291609604079624) (lf 112163408068740) (lf 112163408068740)) (lf 3113076) (lf 774702705502683160)))) (node (node (node (node (lf 548899) (lf 9150422813661565763608) (lf 548899) (lf 548899)) (node (lf 1008894837687255184) (lf 126456051843126) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 7305658325498614562824) (lf 1663051) (lf 1663051)) (lf 3350935)) (node (node (lf 81000834017453136196747268) (lf 8043600157037493141532) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1008922871206674496) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 828744804740546580) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3375413)) (node (node (lf 46731190542357) (lf 981879282807078956) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 1035944469373681748) (lf 12550824099) (lf 12550824099)) (node (lf 1053968771877191842) (lf 909811792493494298) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3375481)) (node (node (lf 120409073868947) (lf 8043735278220454035508) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 1080990361923141732) (lf 69823350956087) (lf 69823350956087)) (node (lf 1974385) (lf 909835988728627270) (lf 1974385) (lf 1974385)) (lf 1116994971498381370))) (node (node (node (lf 7158066364012550996100) (lf 9150539907251877609496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 1053942375477182518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456714) (lf 882780299124572168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3326221)) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (node (lf 11611185293) (lf 1080983764853276736) (lf 11611185293) (lf 11611185293)) (node (lf 991257) (lf 7305631310497920057364) (lf 991257) (lf 991257)) (lf 3309887)) (node (node (lf 117110136283269) (lf 9371900847131911159852) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 14630551642) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076870067985174806694) (lf 882793493264105504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 88521223397525) (lf 981883681524891700) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 855777395541000234) (lf 175926223028272) (lf 175926223028272)) (lf 2023651) (lf 15033524320))) (node (node (node (lf 13221601413) (lf 1053925882802765848) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 8043699252721969889338) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 6493929530858903093260) (lf 5436465227) (lf 5436465227)) (lf 3162395)) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 116561923440716) (lf 12819226795) (lf 12819226795)) (node (lf 140202833862875) (lf 6493992586751244533782) (lf 140202833862875) (lf 140202833862875)) (lf 3359067)) (node (node (lf 819742003801809030) (lf 8855446056262632734764) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622839) (lf 128658296356966) (lf 16711622839) (lf 16711622839)) (node (lf 130857656139978) (lf 855785095410728998) (lf 130857656139978) (lf 130857656139978)) (lf 10469212171)) (node (node (lf 6375596059) (lf 837769590544482358) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 828743704423596040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8523800631) (lf 139646433263627))) (node (node (node (lf 10268844169) (lf 8633850931400998748188) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 981886980059775034) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6510223437) (lf 828753600296828940) (lf 6510223437) (lf 6510223437)) (lf 3162407)) (node (node (lf 1812111379) (lf 810742497637990444) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1144026463994675276) (lf 132503030833297) (lf 132503030833297)) (node (lf 1585320401457250336) (lf 6125039693076896153626) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408231)) (node (node (lf 101715631349911) (lf 8043600170231632674868) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550758555) (lf 1117012562409193562) (lf 12550758555) (lf 12550758555)) (node (lf 140203907735783) (lf 891806190077001770) (lf 140203907735783) (lf 140203907735783)) (lf 981883684142137396)) (node (node (lf 53328528777241) (lf 7822338321638029361206) (lf 53328528777241) (lf 53328528777241)) (node (lf 6912860231) (lf 828747002958528520) (lf 6912860231) (lf 6912860231)) (lf 1720444884563640382) (lf 7822230218754297856024)))) (node (node (node (node (lf 1204357) (lf 83569595121688) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 139650191573046) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 7010555456314998652936) (lf 113813212455107) (lf 113813212455107)) (lf 3547567)) (node (node (lf 112710479093893) (lf 9371765730346996776988) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 1144030862041055296) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112082825364) (lf 675621313334919188) (lf 117112082825364) (lf 117112082825364)) (lf 3522869)) (node (node (lf 83417800140907063963435012) (lf 7822338316140471222316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387172460461703204) (lf 1144030862041186388) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1603345245796859940) (lf 7305676353091263610912) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3473785)) (node (node (lf 8043618171440365453450) (lf 8634031088580233429044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 1117021358502264932) (lf 105015911309471) (lf 105015911309471)) (node (lf 1657386792661942320) (lf 111063023091786) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 119856096297024))) (node (node (node (lf 1409392645) (lf 126454038577176) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 8855473083357955145782) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 8781541966586139164680) (lf 44535388921869) (lf 44535388921869)) (lf 3260687)) (node (node (lf 1433739) (lf 9371900838335818137628) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1053965465221333056) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275482) (lf 855785094202769428) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440961)) (node (node (lf 7822230218758660702340) (lf 126455380754476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040049) (lf 7305676355290286866468) (lf 2040049) (lf 2040049)) (lf 3506559)) (node (node (lf 10537361549) (lf 1008905279289163828) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 16107233392))) (node (node (node (lf 7231862348606289805445) (lf 8634112137980363456536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368229) (lf 8043735281518988918842) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 828747003226963980) (lf 6375989323) (lf 6375989323)) (lf 3293467)) (node (node (lf 5435957257) (lf 1053928081826021404) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 8855392030659290234956) (lf 16040583343) (lf 16040583343)) (node (lf 140202699612367) (lf 7305658333195195957270) (lf 140202699612367) (lf 140202699612367)) (lf 3318163)) (node (node (lf 13745439023113) (lf 1080958476085919788) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614280857) (lf 131957099724906) (lf 136901614280857) (lf 136901614280857)) (node (lf 1071985919098699946) (lf 101166210482214) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 810742494416699403)) (node (node (lf 10805829787) (lf 8264979114614571089974) (lf 10805829787) (lf 10805829787)) (node (lf 5704884293) (lf 666607517010395144) (lf 5704884293) (lf 5704884293)) (lf 17114783975) (lf 1144050654123114616))) (node (node (node (lf 352267) (lf 7822230220953321111580) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1080966172667314234) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 828759097855049740) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3309863)) (node (node (lf 10403094675) (lf 6863008545114027376684) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150666036628746534988) (lf 3691421747) (lf 3691421747)) (node (lf 15101313184) (lf 7231844337501482516506) (lf 15101313184) (lf 15101313184)) (lf 3441003)) (node (node (lf 720660063086346376) (lf 837768491032854580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1532085) (lf 1035951066443448416) (lf 1532085) (lf 1532085)) (node (lf 131407411994831) (lf 7231979457584931782704) (lf 131407411994831) (lf 131407411994831)) (lf 1144013269854748683)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457663250566) (lf 6051252706886319079432) (lf 126457663250566) (lf 126457663250566)) (lf 140203773386943) (lf 6863008534118911098904)))) (node (node (node (node (lf 1335431) (lf 1143997876692058136) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8855419040162426601526) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 891813890416492552) (lf 129206375243971) (lf 129206375243971)) (lf 3227913)) (node (node (lf 7526974222789667537028) (lf 10469507100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 15435874368) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8120967253) (lf 7231817312605183361044) (lf 8120967253) (lf 8120967253)) (lf 3522871)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622771) (lf 9371981933915436531796) (lf 12416622771) (lf 12416622771)) (node (lf 13208400242012121219110) (lf 855785095008075808) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375485)) (node (node (lf 18143888236557) (lf 119858847760436) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 1144050653250650212) (lf 140200551833775) (lf 140200551833775)) (node (lf 974965) (lf 7453367415764194721854) (lf 974965) (lf 974965)) (lf 1117004865827602439))) (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 9150666024534118629430) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495239061920104460) (lf 828743704692031500) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3195157)) (node (node (lf 1695879) (lf 126454307012636) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 131948912345152) (lf 4228243499) (lf 4228243499)) (node (lf 122610245001371) (lf 8191210134026410508308) (lf 122610245001371) (lf 122610245001371)) (lf 3244363)) (node (node (lf 10256524826167014998022) (lf 8265123224305089069100) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630363545429098570) (lf 891813892295540772) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 10201653272)) (node (node (lf 720662262378037388) (lf 1053941275965554740) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 6272523563778688778248) (lf 13624713411) (lf 13624713411)) (lf 958565) (lf 16644137080))) (node (node (node (lf 319495) (lf 9150666008041444212760) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 9371900854828492554298) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 693631313797922828) (lf 7449862223) (lf 7449862223)) (lf 3522845)) (node (node (lf 9731940489) (lf 9371981903129110954012) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 131955086458956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1144037465621479582) (lf 855785094336987158) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3539297)) (node (node (lf 1677910025) (lf 9150638997438796218412) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 139654083887216) (lf 34638576050203) (lf 34638576050203)) (node (lf 69826572574823) (lf 7305793449980110340134) (lf 69826572574823) (lf 69826572574823)) (lf 1008900883591462956)) (node (node (lf 10671579287) (lf 9150422830154240180278) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 6124994647185017716744) (lf 117111747289283) (lf 117111747289283)) (lf 2039929) (lf 702645111464624152))) (node (node (node (lf 1400971) (lf 8486313007608072929308) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 9371981919621785370682) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916739) (lf 101164465651724) (lf 14295916739) (lf 14295916739)) (lf 3391789)) (node (node (lf 12013723795) (lf 819749696892747820) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 7181475939) (lf 828753601236353050) (lf 7181475939) (lf 7181475939)) (lf 3408241)) (node (node (lf 1269787) (lf 981883680853590068) (lf 1269787) (lf 1269787)) (node (lf 1482909) (lf 1144037459110953056) (lf 1482909) (lf 1482909)) (node (lf 140203773452495) (lf 891817192172601406) (lf 140203773452495) (lf 140203773452495)) (lf 1116992772475125814)) (node (node (lf 88521223381137) (lf 8486457137089800208438) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294601) (lf 7305631303900850290696) (lf 4765294601) (lf 4765294601)) (lf 140203706269886) (lf 819738701776470040))))) (node (node (node (node (node (lf 286725) (lf 837753097870065688) (lf 286725) (lf 286725)) (node (lf 1008894837821505688) (lf 119858981978166) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436383241) (lf 738665111048454152) (lf 5436383241) (lf 5436383241)) (lf 3260675)) (node (node (lf 80999653353768227677749252) (lf 819740898383806492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695816810634) (lf 112156897542208) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1744981) (lf 5682272796012252938260) (lf 1744981) (lf 1744981)) (lf 3211569)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8855419056655101018196) (lf 12550856883) (lf 12550856883)) (node (lf 15504007331) (lf 8191210137324945391642) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 8043699249423435006004) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 9150639026026098540640) (lf 35738356244527) (lf 35738356244527)) (node (lf 9372026984762365821102) (lf 107764488208452) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1053944576715079738))) (node (node (node (lf 1335443) (lf 8265096191712208519192) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8855446061760190873654) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 7305766411889671651336) (lf 129207314768067) (lf 129207314768067)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 7822338307344378200092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234445) (lf 1008926169741606976) (lf 11611234445) (lf 11611234445)) (node (lf 991329) (lf 828750302298767380) (lf 991329) (lf 991329)) (lf 3506491)) (node (node (lf 117108257235077) (lf 8634031084182186917932) (lf 117108257235077) (lf 117108257235077)) (node (lf 828761849185206420) (lf 9372026969911710318676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16040911015) (lf 855771895499833376) (lf 16040911015) (lf 16040911015)) (lf 3506557)) (node (node (lf 1279039888305635340) (lf 131953475846196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019321196232862) (lf 765686711295754248) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811059) (lf 891820483728162884) (lf 811059) (lf 811059)) (lf 14630838362))) (node (node (node (lf 13221568645) (lf 8855446045267516456984) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 1035930175722225722) (lf 12282290339) (lf 12282290339)) (node (lf 13758972044) (lf 5903633720499123699724) (lf 13758972044) (lf 13758972044)) (lf 3227927)) (node (node (lf 1187857) (lf 981870487385358364) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1117021358502264896) (lf 12819243183) (lf 12819243183)) (node (lf 1826911) (lf 828750302432985110) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 6715326495144419672198) (lf 9150566939844758159404) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 16107044964) (lf 101717107974297) (lf 101717107974297)) (node (lf 131407411962027) (lf 891802891542118436) (lf 131407411962027) (lf 131407411962027)) (lf 1116976279800709144)) (node (node (lf 6375612447) (lf 9371981916323250487348) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 5682263782215928414216) (lf 15235342531) (lf 15235342531)) (lf 8121147495) (lf 131948912345099))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (node (lf 1515697) (lf 131953878499386) (lf 1515697) (lf 1515697)) (node (lf 16040714439) (lf 7305631306099873546252) (lf 16040714439) (lf 16040714439)) (lf 3326241)) (node (node (lf 11879587985) (lf 6715425585324827770924) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 9150593979034708475980) (lf 16174686383) (lf 16174686383)) (node (lf 6510338081) (lf 7305793441184017317910) (lf 6510338081) (lf 6510338081)) (lf 3506533)) (node (node (lf 88520954929301) (lf 819754092523339828) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325099) (lf 9150593986731289870426) (lf 12819325099) (lf 12819325099)) (node (lf 140203907735787) (lf 7231979454286396899370) (lf 140203907735787) (lf 140203907735787)) (lf 819754091852234763)) (node (node (lf 14966841503) (lf 1035927976698970166) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 7305586267904576503816) (lf 116561454579844) (lf 116561454579844)) (lf 2089087) (lf 8486276976612030644248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371783742546483036184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 128655075131446) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 747672310303211528) (lf 58829979623499) (lf 58829979623499)) (lf 3416479)) (node (node (lf 112709673787525) (lf 8486322014807327686684) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 116554944118848) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 7010438369321756573716) (lf 117112149942421) (lf 117112149942421)) (lf 3391797)) (node (node (lf 46732801155093) (lf 94564711399468) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 1053958868151599188) (lf 12550824083) (lf 12550824083)) (node (lf 1603345245797105732) (lf 828753601639006240) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408249)) (node (node (lf 6862900449933387776138) (lf 8265096207105371308084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956079) (lf 1117019159478976612) (lf 69823350956079) (lf 69823350956079)) (node (lf 62129856716849) (lf 108863999836230) (lf 62129856716849) (lf 62129856716849)) (lf 112159514787904))) (node (node (node (lf 872488965) (lf 119856968712216) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1080963973644058678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058123378647646346) (lf 7453376393276635529224) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3162383)) (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 1117012562409111616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794139) (lf 720657309608706068) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 119858310889516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578646) (lf 126458467762266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16712081639) (lf 891800692518862880) (lf 16712081639) (lf 16712081639)) (lf 3408255)) (node (node (lf 88521223397517) (lf 8486484157588052852788) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 891806192560029738) (lf 175926223028256) (lf 175926223028256)) (lf 2023635) (lf 1138788))) (node (node (node (lf 11074183301) (lf 1080947480969642008) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 918836585276473402) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 7305586270103599759372) (lf 6376005711) (lf 6376005711)) (lf 3195163)) (node (node (lf 5435957261) (lf 1008892085149630492) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 123710025195679) (lf 828752501456273430) (lf 123710025195679) (lf 123710025195679)) (lf 3440987)) (node (node (lf 819742003734659206) (lf 9150593961442522431532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297241) (lf 131956831289446) (lf 136901614297241) (lf 136901614297241)) (node (lf 130857656139946) (lf 882806693175001126) (lf 130857656139946) (lf 130857656139946)) (lf 1008892087498440732)) (node (node (lf 4228112407) (lf 7822257256844736544822) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 7010429355525432049672) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 1117019160754192486))) (node (node (node (lf 684626317392527492) (lf 9150359765465805717532) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 9150566947541339553850) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 7305658327697637818380) (lf 7583965261) (lf 7583965261)) (lf 3211559)) (node (node (lf 5570207763) (lf 8486313016404165951532) (lf 5570207763) (lf 5570207763)) (node (lf 16174686353) (lf 8634112166567665778764) (lf 16174686353) (lf 16174686353)) (node (lf 1843422) (lf 6272613645666841002010) (lf 1843422) (lf 1843422)) (lf 3424615)) (node (node (lf 88520954912905) (lf 8633895980591412068404) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 9150621008329054142554) (lf 105015911276699) (lf 105015911276699)) (node (lf 140203907735759) (lf 855785096081817648) (lf 140203907735759) (lf 140203907735759)) (lf 1080962874132037643)) (node (node (lf 35736342732817) (lf 918834386253217846) (lf 35736342732817) (lf 35736342732817)) (node (lf 113263053914246) (lf 7305604282303086018568) (lf 113263053914246) (lf 113263053914246)) (lf 1720444884563509310) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 1035911484024553496) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 8265123229802647207990) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 7305703361494888349704) (lf 120410416455883) (lf 120410416455883)) (lf 3383707)) (node (node (lf 112711552835717) (lf 837755296893321244) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 14630469696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 117112082825364) (lf 6125012668180596998164) (lf 117112082825364) (lf 117112082825364)) (lf 3359031)) (node (node (lf 83418980732527781374738436) (lf 918828888695078956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387172460461703188) (lf 8634112170965712289876) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1892455) (lf 7305703374689027883040) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 8855392017465150701620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866551) (lf 1144042956669141092) (lf 140200551866551) (lf 140200551866551)) (node (lf 202317723467824) (lf 122058139484240) (lf 202317723467824) (lf 202317723467824)) (lf 6711410699))) (node (node (node (lf 2483134469) (lf 128653061865496) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 9150620988537844842550) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 909801896888844296) (lf 42336231399437) (lf 42336231399437)) (lf 3293455)) (node (node (lf 1695883) (lf 119857237147676) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1117015860944044096) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224209946) (lf 882806691967041556) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473729)) (node (node (lf 7822230220957683957892) (lf 131952938975276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644964582) (lf 7010555471708161441828) (lf 16644964582) (lf 16644964582)) (lf 3539327)) (node (node (lf 88521223348365) (lf 8486511179185817124916) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (lf 1728691) (lf 16107266160))) (node (node (node (lf 1105927) (lf 9150620972045170425880) (lf 1105927) (lf 1105927)) (node (lf 1450151) (lf 8265096210403906191418) (lf 1450151) (lf 1450151)) (node (lf 7449731147) (lf 7010456379322219577356) (lf 7449731147) (lf 7449731147)) (lf 3375389)) (node (node (lf 3288604689) (lf 1116978477548732444) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9150539935839179931724) (lf 1450033) (lf 1450033)) (node (lf 140202699612319) (lf 6494019608349008805910) (lf 140202699612319) (lf 140202699612319)) (lf 3408225)) (node (node (lf 1677910037) (lf 1116987273641754668) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 136355146301546) (lf 16711622809) (lf 16711622809)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999)) (lf 819749693805658123)) (node (node (lf 10805829783) (lf 837769592960401462) (lf 10805829783) (lf 10805829783)) (node (lf 6778626117) (lf 5682272789415183171592) (lf 6778626117) (lf 6778626117)) (lf 17114783927) (lf 7822122132363240767512))) (node (node (node (lf 614411) (lf 8043591149838238384156) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1116994970223149114) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 7010555458514021908492) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 12013707411) (lf 7822239236948668891180) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (node (lf 1843360) (lf 7305631313796454940698) (lf 1843360) (lf 1843360)) (lf 3457387)) (node (node (lf 828746454143238280) (lf 8043618184630142189620) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1532077) (lf 1053965465221365856) (lf 1532077) (lf 1532077)) (node (lf 131407411994799) (lf 7305766433879904206896) (lf 131407411994799) (lf 131407411994799)) (lf 12214255623)) (node (node (lf 87046200935750735069642768) (lf 8043735279319965663286) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 6493974564656153624584) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140204243271902) (lf 819738699360550936)))) (node (node (node (node (lf 1597575) (lf 7822338305145354944536) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 9150566945342316298294) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 909828288926007304) (lf 129207314784459) (lf 129207314784459)) (lf 3260681)) (node (node (lf 7527046286980976582794) (lf 981870486714056732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 15704342592) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510256153) (lf 7305604288900155785236) (lf 6510256153) (lf 6510256153)) (lf 3359035)) (node (node (lf 117108525670547) (lf 8043735273822407524396) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170917) (lf 8855491114249139077204) (lf 12148170917) (lf 12148170917)) (node (lf 16040911075) (lf 891813892027105312) (lf 16040911075) (lf 16040911075)) (lf 3391869)) (node (node (lf 15944730714125) (lf 123157382692916) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833759) (lf 9150639029324633423974) (lf 140200551833759) (lf 140200551833759)) (node (lf 958563) (lf 882809985938522174) (lf 958563) (lf 958563)) (lf 1117004867103031372))) (node (node (node (lf 4630814725) (lf 981868288362102808) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9372062982216054931510) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 7010429357724455305228) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227925)) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 136347495727168) (lf 7449468971) (lf 7449468971)) (node (lf 122060489244874) (lf 891794095449096212) (lf 122060489244874) (lf 122060489244874)) (lf 3457357)) (node (node (lf 10256632912558071889926) (lf 981879283478380588) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 136354475212896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630363545429098538) (lf 101166076264484) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 10201686040)) (node (node (lf 1302559) (lf 1116991671688265780) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 6493884492663606050824) (lf 14161584323) (lf 14161584323)) (lf 958549) (lf 17046683659))) (node (node (node (lf 581639) (lf 9372026936926361485336) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 119859250413626) (lf 11879620745) (lf 11879620745)) (node (lf 13893198023) (lf 6272613637970259607564) (lf 13893198023) (lf 13893198023)) (lf 3178785)) (node (node (lf 10805715085) (lf 9150638988642703196188) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 136353133035596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1144037465621381278) (lf 882806692101259286) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3375461)) (node (node (lf 18143619751945) (lf 9150666019036560490540) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629418) (lf 139654620758136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69826438324327) (lf 891803991053746214) (lf 69826438324327) (lf 69826438324327)) (lf 94564711235595)) (node (node (lf 12819095707) (lf 954863182198341686) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 6493929528659879837704) (lf 117111747289221) (lf 117111747289221)) (lf 206716307161204) (lf 9150287705672744402968))) (node (node (node (lf 1663115) (lf 8633886960198017777692) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 9150639005135377612858) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916691) (lf 7231979437793722482700) (lf 14295916691) (lf 14295916691)) (lf 3440941)) (node (node (lf 14161207443) (lf 8486322023603420708908) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 128657088397396) (lf 12282405043) (lf 12282405043)) (node (lf 6778806339) (lf 6494019610548032061466) (lf 6778806339) (lf 6778806339)) (lf 3441009)) (node (node (lf 50029859676187) (lf 1008905279020466228) (lf 50029859676187) (lf 50029859676187)) (node (lf 1417373) (lf 8634112177562782056544) (lf 1417373) (lf 1417373)) (node (lf 140203773452463) (lf 104465953325118) (lf 140203773452463) (lf 140203773452463)) (lf 1144014369366392843)) (node (node (lf 123705863938201) (lf 8634031089679745056822) (lf 123705863938201) (lf 123705863938201)) (node (lf 663623) (lf 720650712538939400) (lf 663623) (lf 663623)) (lf 1148553160883421374) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 548869) (lf 102264782405656) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 123157516910646) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 565257) (lf 828753600028393480) (lf 565257) (lf 565257)) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 7822239228152575868956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 1117004865827602496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933445) (lf 5903633724897170210836) (lf 5704933445) (lf 5704933445)) (lf 3260721)) (node (node (lf 29139004465171) (lf 954857684640202796) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 9150566961834990714964) (lf 12282388643) (lf 12282388643)) (node (lf 15772442819) (lf 7453376403172240179226) (lf 15772442819) (lf 15772442819)) (lf 3424627)) (node (node (lf 120409073885339) (lf 9150503893848021368884) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 9372026976508780085344) (lf 69823350956091) (lf 69823350956091)) (node (lf 9372026984762097385646) (lf 999906881764573252) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1116994970222804999))) (node (node (node (lf 1597587) (lf 954846690597830680) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 9150593966940080570422) (lf 29140078338053) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 855758701360300040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260685)) (node (node (lf 1187979) (lf 112160655638556) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 119853479051328) (lf 97318390243469) (lf 97318390243469)) (node (lf 794649) (lf 7010483405318030360596) (lf 794649) (lf 794649)) (lf 3522875)) (node (node (lf 117110136316053) (lf 8855392013067104190508) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 9372062998708729348180) (lf 1499191) (lf 1499191)) (node (lf 16577781959) (lf 8191210140623480274976) (lf 16577781959) (lf 16577781959)) (lf 3539325)) (node (node (lf 1279038238836817932) (lf 136351522422836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019320927797406) (lf 720652914045222924) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 679987) (lf 999907975236288582) (lf 679987) (lf 679987)) (lf 14630871130))) (node (node (node (lf 10000375941) (lf 9150593950447406153752) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 1116994970222854202) (lf 15503515811) (lf 15503515811)) (node (lf 112713499443340) (lf 6051207673089068548108) (lf 112713499443340) (lf 112713499443340)) (lf 3277079)) (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 1117024657037197376) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701915) (lf 7305631311597431685142) (lf 69825498701915) (lf 69825498701915)) (lf 3473749)) (node (node (lf 711652314142883974) (lf 1008900881242652716) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136901614297269) (lf 16643981412) (lf 136901614297269) (lf 136901614297269)) (node (lf 131407411765419) (lf 828755801064947750) (lf 131407411765419) (lf 131407411765419)) (lf 85771235622940)) (node (node (lf 2080595991) (lf 9150639001836842729524) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 5903624711100845686792) (lf 14161633475) (lf 14161633475)) (lf 8121147447) (lf 131950724382820))) (node (node (node (lf 9739988966106397196292) (lf 8043555121041219354652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450121) (lf 136351925076026) (lf 1450121) (lf 1450121)) (node (lf 16040845519) (lf 720652911562194956) (lf 16040845519) (lf 16040845519)) (lf 3178789)) (node (node (lf 792721505079361672) (lf 98967589650476) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686289) (lf 1053954470105088076) (lf 11879686289) (lf 11879686289)) (node (lf 53332689952801) (lf 882787995705966614) (lf 53332689952801) (lf 53332689952801)) (lf 3539301)) (node (node (lf 84122774184073) (lf 7822239241346715402292) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325083) (lf 1035947767908565082) (lf 12819325083) (lf 12819325083)) (node (lf 132507192090831) (lf 855777393057972266) (lf 132507192090831) (lf 132507192090831)) (lf 12080021515)) (node (node (lf 1318945) (lf 1116992771199598646) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 675614716265152520) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438225983) (lf 8855211858086892765208)))) (node (node (node (node (lf 1106053) (lf 10201071640) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 131953610063926) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 6494019600652427411464) (lf 58829979639883) (lf 58829979639883)) (lf 3449251)) (node (node (lf 112710479126669) (lf 8633895967397272535068) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1035944469373550656) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295908548) (lf 7231799298206673846292) (lf 14295908548) (lf 14295908548)) (lf 3424565)) (node (node (lf 46732801187861) (lf 1035922479140831276) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1080980466318475348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1603345245797105700) (lf 7305658338692754096160) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424633)) (node (node (lf 8043492070650799079562) (lf 954862083760619572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 1144040757645852772) (lf 69823216705591) (lf 69823216705591)) (node (lf 202317723713616) (lf 999907981276201030) (lf 202317723713616) (lf 202317723713616)) (lf 524299))) (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1116992771199893558) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 891787498379329544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211535)) (node (node (lf 1695889) (lf 8855392004271011168284) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 123152013983808) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 828753600833699860) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 7822122132367603810436) (lf 123156845821996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (node (lf 1974503) (lf 828753601907441700) (lf 1974503) (lf 1974503)) (lf 3441023)) (node (node (lf 10805813403) (lf 8855419039062914973748) (lf 10805813403) (lf 10805813403)) (node (lf 1441187619047604256) (lf 93466340753450) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2023603) (lf 15435874315))) (node (node (node (lf 13221666949) (lf 1116976278525476888) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 9150503897146556252218) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 6125012663782550487052) (lf 7449747535) (lf 7449747535)) (lf 3244315)) (node (node (lf 2214731785) (lf 9150593952646429409308) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8265096220299510841420) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862863) (lf 7305649325995941199894) (lf 140202833862863) (lf 140202833862863)) (lf 3473755)) (node (node (lf 1253401) (lf 9371954890327439704108) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 136354877866086) (lf 12416622745) (lf 12416622745)) (node (lf 130857655943338) (lf 891813892429758502) (lf 130857655943338) (lf 130857655943338)) (lf 1116978477548142599)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 7231790284410349322248) (lf 55530505150531) (lf 55530505150531)) (lf 17114800375) (lf 1117021359777448042))) (node (node (node (lf 106507) (lf 9371720694350722990108) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 1008908577824047162) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 7010528436916257636364) (lf 62128917192781) (lf 62128917192781)) (lf 3227943)) (node (node (lf 1812127763) (lf 9150395803058917769260) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 9150621000632472748108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101313184) (lf 828750302701420570) (lf 15101313184) (lf 15101313184)) (lf 3359083)) (node (node (lf 101715631349909) (lf 9150404814656219037748) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 9150639022727563657306) (lf 105015911211163) (lf 105015911211163)) (node (lf 140203907735727) (lf 891813893100847152) (lf 140203907735727) (lf 140203907735727)) (lf 1116991671687872523)) (node (node (lf 53330676293661) (lf 8486421108292781178934) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 7453178234893030866952) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1720444884026638398) (lf 8043591147639215128600)))) (node (node (node (node (lf 1597573) (lf 1080947480969347096) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 981884781036519478) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 855785093397463048) (lf 129206509478091) (lf 129206509478091)) (lf 3178761)) (node (node (lf 112711552966797) (lf 9150422815860589019164) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 15033172032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295793812) (lf 6272586620770541846548) (lf 14295793812) (lf 14295793812)) (lf 3408183)) (node (node (lf 83418980840614172431630340) (lf 8633995055385167888428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 8855473099850629562452) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029808136231) (lf 7453277327278972731424) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 1286173) (lf 9150539922645040398388) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 1117024657037197412) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175194289) (lf 130854232637520) (lf 16175194289) (lf 16175194289)) (lf 128652189450304))) (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 9371981917422762115126) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 999873890375827464) (lf 44535388872717) (lf 44535388872717)) (lf 3326223)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 126450683117632) (lf 7449485359) (lf 7449485359)) (node (lf 122610245066955) (lf 891813891221798932) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 7822230220957885309060) (lf 136350985551916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 15033204832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 855785095276511268) (lf 1925227) (lf 1925227)) (lf 774702701744422923)) (node (node (lf 10805813397) (lf 9150593965840568942644) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 5903588682303826657288) (lf 5033746499) (lf 5033746499)) (lf 135255098540210) (lf 16644104312))) (node (node (node (lf 73735) (lf 9371981900930087698456) (lf 73735) (lf 73735)) (node (lf 1515687) (lf 954865382295502906) (lf 1515687) (lf 1515687)) (node (lf 6375989319) (lf 7231817308207136849932) (lf 6375989319) (lf 6375989319)) (lf 3440925)) (node (node (lf 5436088337) (lf 8634112140179386712092) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 9371900864724097204300) (lf 62126769446957) (lf 62126769446957)) (node (lf 1144037465621479630) (lf 7305676347593705472022) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3490145)) (node (node (lf 18143619768329) (lf 8634112148975479734316) (lf 18143619768329) (lf 18143619768329)) (node (lf 1116994424628740248) (lf 139653681234026) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 62129856929895) (lf 1071957877524906022) (lf 62129856929895) (lf 62129856929895)) (lf 94567328645164)) (node (node (lf 12819112095) (lf 8486340043499488362550) (lf 12819112095) (lf 12819112095)) (node (lf 6778691653) (lf 5903633718300100444168) (lf 6778691653) (lf 6778691653)) (lf 16577781943) (lf 85772107743256))) (node (node (node (lf 1155211) (lf 8264952078723155656732) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 1144016568390025274) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 7305703363693911605260) (lf 6107603027) (lf 6107603027)) (lf 3195179)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 123159530176596) (lf 3557187619) (lf 3557187619)) (node (lf 1859683) (lf 720660608143589402) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 828750302635278472) (lf 9371783757939645825076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532061) (lf 1080987063388242016) (lf 1532061) (lf 1532061)) (node (lf 140203773485263) (lf 891809488611885104) (lf 140203773485263) (lf 140203773485263)) (lf 12214255627)) (node (node (lf 123705863954589) (lf 8265096208204882935862) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436399685) (lf 828750301493461000) (lf 5436399685) (lf 5436399685)) (lf 140204243271870) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 9150503878454858579992) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1008906378800791606) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 101164197216264) (lf 120410416439491) (lf 120410416439491)) (lf 3293449)) (node (node (lf 7527046286980775231620) (lf 85768618377244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686315) (lf 16107044928) (lf 11879686315) (lf 11879686315)) (node (lf 991317) (lf 693635711844433940) (lf 991317) (lf 991317)) (lf 3391803)) (node (node (lf 117110136283283) (lf 8265096202707324796972) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170901) (lf 9150639019429028773972) (lf 12148170901) (lf 12148170901)) (node (lf 15504007367) (lf 101165807829024) (lf 15504007367) (lf 15504007367)) (lf 3416479)) (node (node (lf 18143888187405) (lf 12080414772) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 9150666053121420951658) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 974947) (lf 891817185193279550) (lf 974947) (lf 974947)) (lf 14228185172))) (node (node (node (lf 9463472261) (lf 8855419023669752184856) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 954865381221597242) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920055308) (lf 7305577262904345001996) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3277077)) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 139646433263680) (lf 4228243495) (lf 4228243495)) (node (lf 122060489244826) (lf 5903651740395191353366) (lf 122060489244826) (lf 122060489244826)) (lf 3490125)) (node (node (lf 10256632915856673923078) (lf 8486484153190006341676) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630363545428901930) (lf 1071957877390688292) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008889888475185176)) (node (node (lf 2214846491) (lf 1144013269855141940) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 7305541231908302716936) (lf 15235326147) (lf 15235326147)) (lf 958517) (lf 17046790270))) (node (node (node (lf 1122439) (lf 6715389547731715719196) (lf 1122439) (lf 1122439)) (node (lf 1450149) (lf 123157785346106) (lf 1450149) (lf 1450149)) (node (lf 14966972619) (lf 828750301761896460) (lf 14966972619) (lf 14966972619)) (lf 3211553)) (node (node (lf 11879456909) (lf 9150666010240467468316) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 9150566957436944203852) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1144036915530023070) (lf 891813891356016662) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391845)) (node (node (lf 2214797333) (lf 9372026947921477763116) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814629402) (lf 1008926170010091610) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69826438291535) (lf 7010555475006696325162) (lf 69826438291535) (lf 69826438291535)) (lf 1080958476085461003)) (node (node (lf 14966579355) (lf 12214337590) (lf 14966579355) (lf 14966579355)) (node (lf 116561924366530) (lf 828744803935240200) (lf 116561924366530) (lf 116561924366530)) (lf 16712130745) (lf 7527046284777389129752))) (node (node (node (lf 1155085) (lf 9150395794262824747036) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 9150666026733141884986) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569923) (lf 7305766414088694906892) (lf 14698569923) (lf 14698569923)) (lf 3457325)) (node (node (lf 12013756563) (lf 9150404810258172526636) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 131955623329876) (lf 12550840499) (lf 12550840499)) (node (lf 7181492323) (lf 891813891624452122) (lf 7181492323) (lf 7181492323)) (lf 3457393)) (node (node (lf 50031738724379) (lf 1116991671687970868) (lf 50031738724379) (lf 50031738724379)) (node (lf 102266662387868) (lf 8855473106447699329120) (lf 102266662387868) (lf 102266662387868)) (node (lf 9372026984762366017742) (lf 999903583229689918) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 102263910039610)) (node (node (lf 123705863938193) (lf 8855392018564662329398) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436399625) (lf 6272631650169745866760) (lf 5436399625) (lf 5436399625)) (lf 3195139) (lf 8855256894083166552088))))) (node (node (node (node (node (lf 286739) (lf 8486340027006813945880) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 12214632502) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 663561) (lf 7231871349203642138632) (lf 663561) (lf 663561)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 100066027552796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 14227767360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704818709) (lf 6493929535256949604372) (lf 5704818709) (lf 5704818709)) (lf 3309873)) (node (node (lf 29139004497941) (lf 11543248940) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 15772442787) (lf 891797393983979546) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 120409073901723) (lf 116560312827956) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 1053968763756265572) (lf 35738356211743) (lf 35738356211743)) (node (lf 9372022478413690945710) (lf 1071964475802632260) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1116994970222805003))) (node (node (node (lf 1597603) (lf 8486457120597125791768) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1035927976699265078) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 7305793433487435923464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293453)) (node (node (lf 1187975) (lf 9150503880653881835548) (lf 1187975) (lf 1187975)) (node (lf 11879686285) (lf 1035947767908483136) (lf 11879686285) (lf 11879686285)) (node (lf 8120967193) (lf 7231844334202947633172) (lf 8120967193) (lf 8120967193)) (lf 3162431)) (node (node (lf 117110136348821) (lf 9150539918246993887276) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (node (lf 15503777959) (lf 7305793446681575456800) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 1279039888305586188) (lf 139650057355316) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 891800695001890848) (lf 35738356162593) (lf 35738356162593)) (lf 13651122103079349665842) (lf 15033491552))) (node (node (node (lf 11074117765) (lf 1035911484024848408) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 7822338323837052616762) (lf 12282355879) (lf 12282355879)) (node (lf 13758922892) (lf 6272568601973985820684) (lf 13758922892) (lf 13758922892)) (lf 3293463)) (node (node (lf 2214731789) (lf 8855419025868775440412) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1144050653250650176) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195727) (lf 6272631657866327261206) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 819738705199775878) (lf 8634085127377715462188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 17046683748) (lf 12416639129) (lf 12416639129)) (node (lf 129207851638955) (lf 828759099599880230) (lf 129207851638955) (lf 129207851638955)) (lf 10470088732)) (node (node (lf 4228112411) (lf 9372026952319524274228) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 6493920521460625080328) (lf 15235375299) (lf 15235375299)) (lf 8523800679) (lf 136348770959460))) (node (node (node (lf 10268778629) (lf 8486276978811053899804) (lf 10268778629) (lf 10268778629)) (node (lf 1515657) (lf 139650460008506) (lf 1515657) (lf 1515657)) (node (lf 62127843434573) (lf 7010501415318493364236) (lf 62127843434573) (lf 62127843434573)) (lf 3195173)) (node (node (lf 1543675923) (lf 8043591158634331406380) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1117004865827799116) (lf 16174686381) (lf 16174686381)) (node (lf 6510223393) (lf 891795194960723990) (lf 6510223393) (lf 6510223393)) (lf 3359079)) (node (node (lf 88520954929289) (lf 100067638165556) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824107) (lf 1080983764853358682) (lf 12550824107) (lf 12550824107)) (node (lf 132507192090799) (lf 8781505956480817807402) (lf 132507192090799) (lf 132507192090799)) (lf 12080734260)) (node (node (lf 35736342732825) (lf 1144014369366474806) (lf 35736342732825) (lf 35736342732825)) (node (lf 116561924366468) (lf 5903651732698609958920) (lf 116561924366468) (lf 116561924366468)) (lf 1720444884563640414) (lf 9150359763266782461976)))) (node (node (node (node (lf 1138821) (lf 981868287690801176) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 7305676339897124077576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3482023)) (node (node (lf 112711552868493) (lf 9150404801462079504412) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1117009263874179136) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295908500) (lf 7305586274501646270484) (lf 14295908500) (lf 14295908500)) (lf 3473717)) (node (node (lf 46732801122309) (lf 1116987273641459756) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 1117009263874310228) (lf 1482805) (lf 1482805)) (node (lf 13134604253569890156580) (lf 6494019613846566944800) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3449251)) (node (node (lf 8043618172539944263818) (lf 8486457135990288580660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251522628260181950494) (lf 1080992560946430052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 202317723713584) (lf 1071965575314260038) (lf 202317723713584) (lf 202317723713584)) (lf 119852807749639))) (node (node (node (lf 2483101701) (lf 10201366552) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1144014369366769718) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 8191246156226359771144) (lf 1679437) (lf 1679437)) (lf 3244303)) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1035951066443415616) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275530) (lf 828759098391920660) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408193)) (node (node (lf 7822230220957885309074) (lf 11543543852) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040039) (lf 7010528450110397169700) (lf 2040039) (lf 2040039)) (lf 3473791)) (node (node (lf 10537361557) (lf 9150566944242804670516) (lf 10537361557) (lf 10537361557)) (node (lf 175926222913568) (lf 12348989520) (lf 175926222913568) (lf 175926222913568)) (lf 1859795) (lf 15704612970))) (node (node (node (lf 13221798021) (lf 1143997876692353048) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 116560715481146) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (lf 3277083)) (node (node (lf 3288473609) (lf 1035913683048103964) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8634031101774372962380) (lf 16040452263) (lf 16040452263)) (node (lf 140202833862815) (lf 828753600967917590) (lf 140202833862815) (lf 140202833862815)) (lf 3490139)) (node (node (lf 18143619768341) (lf 1035922479141126188) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 139653412798566) (lf 16711622837) (lf 16711622837)) (node (lf 129207784521898) (lf 909828290939273254) (lf 129207784521898) (lf 129207784521898)) (lf 1116978478823964700)) (node (node (lf 6375858207) (lf 8043618185729653817398) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 7305577260705321746440) (lf 55531042021443) (lf 55531042021443)) (lf 16712130743) (lf 1117024658312331376))) (node (node (node (lf 221195) (lf 7527082315773431414812) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8855446063959214129210) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7584096337) (lf 7453250294686092181516) (lf 7584096337) (lf 7584096337)) (lf 3260711)) (node (node (lf 10134659219) (lf 9371756731943835041836) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9150639015030982262860) (lf 1466419) (lf 1466419)) (node (lf 15101313184) (lf 7010483408616565243930) (lf 15101313184) (lf 15101313184)) (lf 3391851)) (node (node (lf 6789122479188201341064) (lf 9371765743541136310324) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 9150666044325327929434) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140203773485287) (lf 101166881570864) (lf 140203773485287) (lf 140203773485287)) (lf 1116991672963498036)) (node (node (lf 53330676293657) (lf 9150503894947532996662) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457193447558) (lf 693629114774667272) (lf 126457193447558) (lf 126457193447558)) (lf 140204310388959) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204359) (lf 1116976278525181976) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 8486484158687564480566) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 882806691161735176) (lf 120410282221763) (lf 120410282221763)) (lf 3211529)) (node (node (lf 6346382602072256233604) (lf 9371783744745506291740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 819264) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 794709) (lf 7010456383720266088468) (lf 794709) (lf 794709)) (lf 3424567)) (node (node (lf 99516071190675) (lf 9150503889449974857772) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387172460461588500) (lf 9150621005030519259220) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13208400242012121219142) (lf 8781442900588476366880) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 18143888236565) (lf 9371900851529957670964) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 1144046255204073572) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175186096) (lf 7305793463174249873470) (lf 16175186096) (lf 16175186096)) (lf 136348770959424))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 9150639002936354357302) (lf 12148056197) (lf 12148056197)) (node (lf 1495239061920104516) (lf 6272559594774731063308) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178773)) (node (node (lf 1433735) (lf 10469802012) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 128649974808640) (lf 3154468903) (lf 3154468903)) (node (lf 122610245066907) (lf 101165002522644) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 139649520484396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 128657893703776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030076604459) (lf 882806693040783396) (lf 61030076604459) (lf 61030076604459)) (lf 819738698689216523)) (node (node (lf 10805813389) (lf 1035926877187637300) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 6051162634893771505672) (lf 13356277955) (lf 13356277955)) (lf 991349) (lf 16643981323))) (node (node (node (lf 188423) (lf 9150638986443679940632) (lf 188423) (lf 188423)) (node (lf 1368201) (lf 9150539925943575281722) (lf 1368201) (lf 1368201)) (node (lf 7449731143) (lf 7305604284502109274124) (lf 7449731143) (lf 7449731143)) (lf 3490077)) (node (node (lf 5436219409) (lf 9150620974244193681436) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 13691027532) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008928926708908190) (lf 7305703369191469744150) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795)) (node (node (lf 2214797335) (lf 9150620983040286703660) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 69826572574827) (lf 7231979452087373643814) (lf 69826572574827) (lf 69826572574827)) (lf 11543085067)) (node (node (lf 14966595743) (lf 8855274924974350483510) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 6051207670890045292552) (lf 55531042086981) (lf 55531042086981)) (lf 1144050661371723958) (lf 8043483061248158040088))) (node (node (node (lf 1269899) (lf 810733701544968220) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 9150620990736868098106) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 792710505600253964) (lf 14698586323) (lf 14698586323)) (lf 3309867)) (node (node (lf 10403111059) (lf 8043600165833586163756) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 14227898452) (lf 3557187603) (lf 3557187603)) (node (lf 6913040483) (lf 7305649328194964455450) (lf 6913040483) (lf 6913040483)) (lf 3375473)) (node (node (lf 828750302635262088) (lf 12080119860) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482925) (lf 1117015860944076896) (lf 1482925) (lf 1482925)) (node (lf 140203773485231) (lf 882809992917844030) (lf 140203773485231) (lf 140203773485231)) (lf 1080963973643681803)) (node (node (lf 123705863954585) (lf 954863183272247350) (lf 123705863954585) (lf 123705863954585)) (node (lf 581701) (lf 7231844327605877866504) (lf 581701) (lf 581701)) (lf 140204243140798) (lf 8043600154838469885976)))) (node (node (node (node (lf 1335435) (lf 116558433779736) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 8486511180285328752694) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 999900281473581064) (lf 129206509461699) (lf 129206509461699)) (lf 3178765)) (node (node (lf 253969) (lf 1116978477548437532) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 16643981376) (lf 97318390292621) (lf 97318390292621)) (node (lf 696345) (lf 6272613642368306118676) (lf 696345) (lf 696345)) (lf 3440955)) (node (node (lf 117108525703317) (lf 954857685714108460) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622741) (lf 9371999948313946046548) (lf 12416622741) (lf 12416622741)) (node (lf 16577847527) (lf 7231979448788838760480) (lf 16577847527) (lf 16577847527)) (lf 3441021)) (node (node (lf 10477894764999764770828) (lf 126455917625396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019321196298414) (lf 9372063010803357253738) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 974931) (lf 8191246185913173721150) (lf 974931) (lf 974931)) (lf 14228217940))) (node (node (node (lf 10000343173) (lf 9150566928849641881624) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 12482773050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 666609716033650700) (lf 112713566560397) (lf 112713566560397)) (lf 3162391)) (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1117019159478976576) (lf 7449468967) (lf 7449468967)) (node (lf 122060489179290) (lf 6051252714582900473878) (lf 122060489179290) (lf 122060489179290)) (lf 3342673)) (node (node (lf 100615582834835) (lf 8634058105779951190060) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 15435874404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630361895557480490) (lf 7231979450987862016036) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83569594793995)) (node (node (lf 2214846487) (lf 8634112153373526245428) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 630578719991365640) (lf 13624729795) (lf 13624729795)) (lf 2023543) (lf 1117012563684425818))) (node (node (node (lf 1237127) (lf 6862963500321660567580) (lf 1237127) (lf 1237127)) (node (lf 1515685) (lf 12483067962) (lf 1515685) (lf 1515685)) (node (lf 16040714443) (lf 7010483400919983849484) (lf 16040714443) (lf 16040714443)) (lf 3244321)) (node (node (lf 10805715081) (lf 9372026939125384740892) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1008918473428697164) (lf 11879702701) (lf 11879702701)) (node (lf 1843297) (lf 101165136740374) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 1677893641) (lf 9372062976718496792620) (lf 1677893641) (lf 1677893641)) (node (lf 1414162721943142426) (lf 8486511200076538052698) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69826438291503) (lf 891813892698193962) (lf 69826438291503) (lf 69826438291503)) (lf 1116987274916986924)) (node (node (lf 12819095703) (lf 981884780365217846) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 7010438362724686807048) (lf 954875284410613892) (lf 954875284410613892)) (lf 16712122552) (lf 94568200896536))) (node (node (node (lf 42334217707533) (lf 9371756723147742019612) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 9372062984415078187066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 8191210129628363997196) (lf 14698569875) (lf 14698569875)) (lf 3522861)) (node (node (lf 14161240211) (lf 8043618180232095678508) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (node (lf 15772475619) (lf 101165405175834) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 1144013269854847028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 9371981940512506298464) (lf 1564735) (lf 1564735)) (node (lf 9372026984762366017710) (lf 1071961177267748926) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 12483354682)) (node (node (lf 123705863905425) (lf 9150539923744552026166) (lf 123705863905425) (lf 123705863905425)) (node (lf 581641) (lf 6493992579054663139336) (lf 581641) (lf 581641)) (lf 3227907) (lf 9150404799263056248856))))))
set_option maxRecDepth 524288 in
private def p25100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e36b86568ddb1bfc37946bb8dfe1aea370c6ff0dc1169e39485a68dcf1ca437646bf8e521b9a355c6ab0d7d198637a86608bfb1c5c2fe46678e2e199a2f0c7250bc11c0e39185e08c0b1c842f045a78e06169a005c6050015180e301800a8bff17fc00545fd8bfa002a714c0591c5138f607680571c793a860de8ea09bd316f46f44df580f237d26f8c0791be137ce03c8df29bd701e46f5442580f6109204ec0750139109e03d8426885701ec215424b80c2092a143c079050d09fe03c827e850301e4140428380f20a0a6dfc0791b7d0a1603c82848297017c0a5406b80ba01aa04cc0750131025e03a8096813701d404d414580be05126dbc0771b6d063603b818c831701dc0c5419180ee06421f7c06307dd0fc603183f09bbf0efc6ef4dad80c236b2339c67304e13a8e2e58dc29d4301bc074819702fd3a7e28280289d3b03bc0a3c05f028d3a6e14b868f0cfb1bfc33e4e53819e394a74cc1d30293017c0a4414380be074c0b381429ce3071c02c83271ce10fce03183f29d2f075c26e4e9583ae136a368c5630bf11aa636886a88c931c543244e6780da03241488033010519c60058e670ce13a4e073814f026d3a4601283e49d1f03c40144e8d827e04026e0c0791b813a2e16585868c630a440648e26847f016411f40a38c62028a723ce47010d224e440838911253a2617180c08c7b1bd431e41f1874e07c2743c7010d6e1ad41d74e85868e0cda714c2b71c513a0e03c82c1018110a603d842885d30ba4060442d80f610b2740c3271c7139fe23284dc9cf739ec2164e7d84a6165a73dc01b018118ae31580a29c5b38b411f4e7980aa00bc0324e4182aa03341588e3885bb0e9c16e4e3980aa39043688671047a001c0018e389c83015430e86471c8139de321864c8c5b002c051862d0bf919de36886769ceb077c19b4e479c8e028a739c6190c4539c6076813684df0d641374e6f85860e8a736c07104dd39ae1c283a88d3b1c7434e4e4d8cee1b4431342a580ea03741528e4c9cd31c3435846098c121afa733c6d10c09384e2ed871b8bc21c2c38e871a8d37384c34d470d8e1e1c32319c633014537a617983128ce719cc6f482d88d5b0ea4356869a9ccb0bcc188c5bd0621398e2db85c10bb5398627b8dba9cbf0be41c6835c8367036c0d94e5d8b6e0bcc1ae869b0e521c242ed4e4581b2391272dc0df040119d613880a30c5a19d272cc7150ce519b6383866c9caf197c30cc7070c31394e02c8e529cab1ca434d4e238cea388c16d4525807e1492729c02d00c9188638b86209c4b389416d4dc38b4e17846e187029ca31c9c2f54e358b4e38d436d4e4f9bc21432726c047012d390e0388059041e390c138866b1c971c5c33a4e49837a066405180851c8f18ac38a861e9c8b01d401e80968c6b219c43c8227119d182605186090c6918be31780a2865b077c02f832d0291390e107823e9c83019400081369c7f020c16c86211c471c5c34146878d0e028a321c7070c851a1e318851d026d181e3038686836701d40d98e228c7f1c5431f4e3b80ae38ea327c6f50c9d38f60e281368cd31c54334464b8e2e192a316c7170c59196e32d81f2831f01dc0c74e3b81da1806051862f0c02190c09c46458c8a1bd43374e39826e019431f87150c2938de0f881110cba18e638b86389c6b1ca43814e2b80f238aa6eec07b1bb938ce30386709c6313e4717c5390c27184c37646ef8e561c743774e2d8ce2028c30386329c570b24141419380ee064a714c20f0479064e07b81929c4f0b64712c0a30d021c543154e23808a025a37ec58f0c1f183c37e4e218e4e17a2705c07703250e8623084ea873f0e8405d839e8d3315a42fa46118c221a6210dce0b0d35086610c821b0b69387e0be81a09b971c2c305c60b0e36372a70ec70b0d171c74345460d8e1a183435883a89c370b4c1d44e118bc213a4708871a8e4f1c9c309c6130e331c642f04e199c021b4a356c6130d59385e2de8e069c2b17242f54e138c261ab41d546938e521a4a38fc71f0bc1384638e86d29c1f07b41d5468d8d1a0eac30686b09c1b1c9c705c7290d11382618982158bc208543464e0783da38161d58e038d5e3806305871b0bc11c1638285a68d871c3c3614dff8b9a17d2364c7290d9137f66fb85b49bf719546fcc70f0d1937de01180250a1137d610f82cb050137ce164827e9be30b1c1404def8bce163439387290ded37b62e48389065137ae10882a104fd37a638a86809bcf02a405684d68d4f1c5435343eb80c60faa292c05d01be05ac035451d8dea19121f6c3ed0a3a14942da4de5816602e40144de38b7214446f0c5e10dbe0856387871e8427084c10a85b49bbf018c22d83ea9bbb11742164ddb81be074c0b382009bb311940604dd781ea12026eac44908e1082626284e88407082405482029ba7243c1b98a449ba317342ef4dcf8176081226cc0e305d9135626c80bd09a937362f083a90e361c743574dcb8b6e17826e4c40b1b8f12bc6e2c5e10d92370e39487189b830b2c1414dbf842e09fa6dec40b0a7936ee2db85db0a1a1c2c36ec71d0db90a4e14985e10cfa1bfc3904db98e521c9a1a5c34b0bbd36de07f818c9b6b2ce424c8afc9b6711e423d80289b630b542c94daf85f20e041ad4dad842e0b1c1254dab89462a526d4c2d50525369e235846f15c5) (q (ReplayFast.packedGroup 6 0x176c70e83149f3f1a3c38883150b42176a7cec1d51e893e6e35e86e29e53181435d843c9e3737e435b8f1b06251c8e27c8f290a711bae39186ea9f3302342214e9180223a427cbc04901393b2603d80791d91327e2de8c9e8df71adc37d4f9589f2143478fcf1f0dc93e4e2e28e129f23130c2744f8f8b9613f46e146998ba21a627c6c5bf1f170dfc2fa4f898b760be41c68d1e9f0f11ac2c64f8589ee16e46e1462d876a18b27c1c46f1ee53e062d585de9eff17147874f7d9b7217a27bdc38d1acd3de62a985e899073d8c3854c37986e317c1ac8c829eef14347bac6e10d1d34ce17881070625314e1788312989b089c6dd4c41988231341938c52990701d403b8c8318bd31ce147828b18e5327e10a8e6498cf319c1468d32992b01ec03a844298b701ec03b84c9097d30de03c8c95186e06640cd8c9e986f325403a8079186e065c62d4cbd80f601dc649453f89f209b4205853e992711dc2604c8399260c9c6418cbd033a3102674c51b0b69324e03a807719d2324c0ce8c4c9ee71814307858c9ee309b41af853b1edf1bb435046fd8dfa1812675c6050dc2142a64ac07500f201dc6278ceb033a3252309c6130a750cae1958f6f0bb533be302860f0b21329603d80791da5325e27c850c98bf01d403b8c3b992e30ec652819b18bd325e64b8cee9b8b37142584f658d223d927b7c6110e253db61798e089ed70e047024f69803a02bc0a54c59833a065c62c4f678ac6165a7b2c7130bb5325e64b819d18a530ee0cb819918753d8e2de8e009a3f09b438c8e5506b5087610e821f0b69340668f81991a013d8610582289ebf076c1b6818a9ebb171c2f44f5b83aa03027acc0e31eaf075c0604f5588c60fc214dc2c105363d4e108827e9ea307547a34f4f808201aa7a6c4f90a1d3d2e16a8dcc9e93183c38842718a6e09c2736c02b08620212726c28d0106393473640ed838a03b40bf4f4785860e72739ce7301053d1603c82c901813d0e06780648c03015c3004e7781ce066c0e2817f1cee04e27a0c28d041e39b279fc04f00513cf6106828f1cd93cee28085d50b693ce60ec80f702953cae22d8f2a9e6f076c1b682c907393cd61b68df2868b173c1a285de8d6337e43584d6784da155c6b34f3389ee1432398c6d50e6104d6078818a825f04d4008812e9e6316f438c4f2f88ee1232796c4650b093cae1df83f29e53142c793c6b70de10f9e2de860487bb0f7400a83e69e4b181430785929e47012421f83b907bd3c861788f1f8d220c4278ec477091d3c6e2d1850a9e3311dc2494f1785e20e241954f158c0a1bb429f4f1385f60c8a788c5c11e1f16dc7094f0d87961232174c47709750b8617082e89e1715b42b581f509dd3c262b680c09cd339a41d541f583fa07d40604f0783ca13ba14ac2d505293c1608681a49e0739543294f0184f2152a77fc6590bc13bf62de871905e639541af4efb85e60d7a77cc70d0de110e623684389def01d406d80c08133012404c4c77885210b41dc844681a3034406280cf18ed10ce27f8548806b03242198035010d3bd60648433006a1c5a779c03d01313bc60ec80f7031512de25b8db69ddf16541764ec181063b040f9413783960c9c09b4eed891e0f92775c0f103a206a40c54ee98316063c07f84ba84e30a2c10682709dcf077c0a24e9f8a0e3a7a772c4ab09ad3b8e28485b49dc30b0c1764edf8ba617ca1e1c3c3078216d276ec3271ce2191411e4edb864e039c7148645026d3b662b585f29daf017c0ef80c09dab15d42f94ed38ac61532768c0c500560192767c1e307393b361ac81c702fd37660f18dd89d9716142c18ec989fe153a763c56501813b16077814a9d8707cc0428ec18c42197275fc72507c53ad62328eb4865f0ccc19785b49d7b11841f94dd985a2376275dc46107e13ae604181110c76188a72bce5703e53ade1db846107d53ad62f88e929d4b3a940884eb385e60d6a758c32507393abe188868b0d5e0ea2756ce550e313aae1db83ea9d53009c1f04ea782723a9631f86368cb718ac32d4e9385a2161272ec02304713906720839c9c93077c0a44e47842608e2721c3b707e5390616885f29c4702fc1ce4271855e388c13842a9808e036c154833c9c7f37842874e2d876e0f826d5c3b707c519ce038828b041a19ca394c6b507551c961de83bb0b691c76064803305221c72391c6bd0e051c860778144867b06dc04b4335866a16b419e4673855e19ca38ec06d1c7d18c603686308e2f01b4723471580b238b2387c5c51cb91c1e0638e4887db018c1f6426f80e209ba16ec2b305b91c166d58a9e8dff06fc74946f5837e3902379c2b71c85019602a80648a1f16e4287417f80de05fa11ec0590479021e0368086811301b4044427180e209c20c0c06f0301060e0378182810701b4041424180b2090209cc057027104ee02b813a827b015c09e413780ae04da207c073081d021603680848dd711b421b43158b7a0c52189c5bd06250c5e2de8316891316ec244427380e209ca2edc5b70bb514462dc85108a1716e4285450d8b72143236fc70f0e091b5e38786ea8d2f1c3c34b46b78e1e1b7a33cc71d0cf117fe38385fe8c771c1c31d462b8e2a18aa35ac6b70d691a9635b86a48d231adc348467f8d6e19fa32cc6b70cb11b5636b86d48d9f1b5c36746c78dae1b1a35ec6d70d79) (ReplayFast.packedGroup 6 0x2560448cbb02b6040c031805f00ba362c0b780950e7906c665d819d035a027c0df808902b6033401680b500c6018400b81b1012a356c0e2818b06d20d946b48d9d056e3a020e2c06100c6356c0df815b019a02dc05a801906ea0dec13f8d69056e3a0471c8eb11b3906c60df80cd1cad027e65d806300be33746738c4b012a027a0d6c0b5014e005c00681b119e6025a04fc0b700c6017c00c819d0e960dd41bd827f0eb23354146828f19ae0964666408980ba018c65d8089183102562728fb681130174031805f17c6054c04f8483090e309c04a808900ba018c02f8be302a6040c1b6408980ba018c02f8be301ce018460480b9016e02d400b865d027219043238e4b0d5238cc0448beb031606b41ab83691846303c15e8327071e083c13982410bc6156c29a85130b0e30c2044c05d00c6017c5f180e70272190431c8621003600341ef842f00c23024053806f01122ef47918097185630b415182a70892304c7f580d71c75022607380311cee066c044811106ae0a24187837c812b027c241806300ba121c613849700be2f8c0a980e7012a071402e8063177a2fe4063864a838b1ce40fd8fbe812b006c00683df00c2018c02e8c0900be2f8c7918095185630b4039844904c6304c15880d70c0206fc0e28bf916962faa04fc05d00c6017c5f18153020602d400b879d013e2ef432f8beb031a06ac1b6465f80ba018c02f8be302a6040c3ce809f177a029c006865f012e1d1c3d1817d06e61dfa32fc05d00c6017c5f18153013e2ef408181b706db05c439c409f80ba018c02f8be301ce027c5f581c51d4e197a04fc03100ba018c02f8be301ce018460480b5002e06347058195022618dc31d863f0c4604dc09c8c23013e0db40418fef181d1e7678e879c8cbf00c40cd81128c9b18ec32641ad816a005c0d6465d80ba018c02f8be3016a005c0e581c518462fac0d6c1ad06ca062a325c05d00c6017c5f181bf01ce018460480b7016a014c7ed81f30cbe1974321864b0dfe04dc1928c23073a0d5c1b28ea117d53f6e031805d033a2ef405a80a700c6017400b800d032a065c7ed80969d8706747614bf797ee2fec1fa8bf89fdf0a341478c1304b230027f5c2b11fd53fb61fa8be49fd70adc6064e5782aa395c0324fe98522021a783c4c31e0d182630484709fcf082c11e4fe584da36ba7f1c5590a2d3f862ac83891eb93dd67ba8c19080a36027bac3ff07ee305a65dcf751fbe32ec7f18fe5098601741fd84eb1f721e9c0b68fe09fcb018c02e84c3185a138427587a69fc73f7c261806300be0ffc2038ce702b21ce41a9816d0f6a13c425187a69c3b176c70e83129fc3138c5fd4fdf80c63f7c7e9c3ff080e362a7bacfe307fe3f4a288cf750a213f4e65d8fd31fc6018c2038fe11b153f8e7e98cbb1fbe3f86279816d002e003418f81b502553f7e031805d1fbb30641fd8c1c9fb733cc5f546838cce1a0a694c2911c491c5e158820b05221c5c04383e90c4619b411f4d279a4e0ff46944fd98b420c4a7e0c06300c23f046ad4fd5880e350a65dcfd500c601745e7840719753f4e7e987a69fab0ffc7ea4fd786ea06327eac05d07f62f427e9c4df1f6d1c1e03787069fa30af47404fcf842a314a679c3730315315e62b8cf30336318a62bc19d032e315a7e6c06300be33140a88ca89f9717042f34fc9883615227dbcfb709461ed27e3c20b0e292f9e0e28e3a9787098c2cb4bb397662f145d8819917852ece5d98bb503362f9a5d9c19d032e2eca7e2c2270a213e3e1788f8e9f8713dc2854bcd979e0fd45e64eaf85e23aba7e0c06300c201741fd840718113efe24b87a69f6f3edc1a98fb89f7b3c7c7994fbb97b6054c5e34fb98e7212943d34fb780ba3edc60f8fb71f7137be2e385591bdd3ee603183ff1b193ede05c80b50bbe173426d4fb582ae2f727d9cfb302aa056c6444fb3994605446614fab87521ad4399471585621c527ccc5af0b6608827b8c28706e60a025a8c2bf047d00f601e80d900d512466d984908ca3118c1f9462587721092137c0e903360602003c5d30be9000e15a80c90c5d00061ac828d000605fc000800716a1000e328864f0cee18941378003010539361ba8096830712b40c14b51855e39325a5c0db0356025a531c3c70b69058e0b181448f6703ec0a547b1895606541ab817d031e2fba351c5c30b8a16fc5068b4b0d462cbc26485f70be60dfc1c985530ade298c5a885b70b4216742f087190d4a1b9c1ae853902f2102425f46a38b862d2c2e28a0d0b42167c2db8fb306fe0e641cd839314c63dc426184cd0be21a8c27f85e10e321a94364835b095e09ac20485508d471ecc3d880c10d46298a7b8c7b30f6216fc2f985530af215bc0608b510b4216747b8859d081638ba56cc6ed0a711a8e5a88dc915b23e641ae8fab0d453ece2ce859f0b7e16842e18a9d16961ecc3d885b70bee17d426184cf099a154c2bd856f01822d447d98a6306e20dcc1ba89a3126622ec2f086050e321ad434886ed0d920c44189853b09620a2c0cb83ae8d9b1bb43664fb396a237247b8cad916a212ac7cc8f711266023c7d8cc7708853e66255817d1176023463b8f989f5f05e41ae4fad8e161b742854fab8d9e12c27d4c5691f4f17442f94fa58b9e0d242ef4fa387aa3e8627c850a9f3f0f4c28543159f3e1b84286859d0b46))) (q (q (ReplayFast.packedGroup 6 0x28b45178f6d0a56289a7f8cff11ffa14c455d4ffd860610247fe8fff8b76178432c871f1bf2043418b83130b463c54135828f05163c146e6817906fe0dba7fec53112a53fee2758ff49ff326dc7fbc10d0b7636fa7fac10d0b7612647e78a1c936f26dc4d04e8985d63a224dbc9b71fe316ec7afc71f0d6e3e8a4dbc5bb081226f430286ed1eda26dc7af85d909d63fc27f9c2491d093fc64dd849913613fbe11384fd1eed3fae2e685f29fd3248c58989fb16163f8e11384f71eef3ddc7d64fb38b7a38c438f85531bf217cc2e689ff1f66249a7efc5530be616fc2ed4fdb8b963f662dc8e129beb13ac6fa4ad995b21a3a7eacc5311f13f464db89bb09fa18142e686ed1f9b17cc2a985389f83170c2ed4fbf8b7a3eda7dcc04701393ede1138ede8a1f16ec38f86b70a1e13dc29588d49f67089c7d6c2f10621298e1e28a6292af257c4ab8f6d89fa156c29c4f6189f233aa790cf210bc13d7e29589ba9e87175439e468d87121a327a0c703042a0c4c36385a509113c8e1e385089df7088c6f14ef387263bb62e985f688b730c424443bf877e116c2134eeb937630ac4e247298e521cca76fc4f91c9d3b766f4831305e2274a76dc6b71e993b0e05e83a49d1f01ec246848f07723a3a760c6f10d6e3e82758c0f102553a9e2db85b913753a8e77584ec8e2f032438b4b3789462cda750c1db074504c60128015026102e608183128037006c05c4e818b920e242f44e778b8a176a739c3cb1f4102e605c842c9ce30f1c2164e5985c2165a72bc10d1c9716f47b64e3b8d8e1b8a70ac45f0596385271cc5d10a5138561438027085937d624c8b369be3076407b818c8d1b1a346294dbf9c021c7c3858df91fb2176a6bac49916a535a60f681a69a833bfc0d34d3189ee33aa693c47509ee0bc47514b1b963615645894d219bf20c5a5bec5570ab62df258ac5570ab62c52689c4c515e50b9e17385969a23375c2da4d0d88be165a37ac6f502e9086e77d821b1cc9341e2aa8b1899ef0e145394cf39b72331266ac5bd19011b7e36f86f0999b16dc2dd8994998b15647ae4cbb83a20302640ce010e16398a32fc65f105931f62dd810d18e531d634e8dae98e7085418b4c6b866a175a633c1ed0341318e05580a9050e008c0c54c4b8b9a17da615c5b9185530c62d28312985713e478a4c1389322692000c2b30001303e0278eec97df031c760473983c2052a01cc0390e7102d606380b4977f171c7f14bbd98e6319a001c06d00052e9e0e58eda96a30af476e46ff8b621bfa0e4c0331fd1060e0e48182969700bc7b042dd81a60b72053c1dd014d05c606e817082c7074c0b14aed87123852044c2c9011112de0ee84b6858f0b1c6df47b5808e08e23d8c52d07e51e9e214842708ee0ee4249479d80de01c477d477f88ca1d6616580c08e97061430e47478cfe16f42f0473d86060cda39cc48702291bfe1b783731be90cf606d833c8deb052476281768d53117c16585450b01197e7d98bdd1f66055c5fa465d962e0f5c576428980560a22322c6450279192e10582bd0479191e06c8ef28c8300fc07781650259187623b84bc8aff077409a457d8b6a1c941b6c50300510a9e2908650842f085c6f84289818a39cc032427387463b7c1ce42598a0a10642a44241805a3d0a0e2c1df074906c62be80bf0afd06b62ac85e90e5a1a5c36b83290b4614620b8c29f0273012404b40ed808601aa02ec5c300b9017e1788dc280bb13dc7d685da803314545a8400d803200341ff805f00ba0fec5f240b580623b0a053c4b9031902261b18dea80c706fc031400d80320ffc00687a709463f7c0448fb8801b32ec0a98fdf001a1ed41a98738801b00641fd8cbb02a6040c24e879d020602d4053805f00ba005c00687390f4605c40fd8747031a1ec45f7877f1cee2efc1b98096816f16dc701408986a61ed2031c0d30c0101860df80e70271014e0e681388033022465d805f00c6006466e815100ba040c0b987388033022403182630032101c6ba401980c2014c65d8089005a018c00d800d019e03b40a880e700323f041588e530c2a185c30e86690c72181c12f8fd5041608fc28983e3016a029c00684830226065404b828905b6162410083530a6500660768151019e00b40318fc11ca6185430b863f0c42097c00c84071901006600d800d003210bc1f0401980c60064042808703363fa4144828d016e33dc79a8d3081db018c02f840719cd02de031805f199a3504073813680c302240318060813f0b541d74061880e10146d1405380c6014c68d806104c6344a04ac1cb1fa1018665d806300be014c66280e700c2343408180891f9a02d400b8e530562185472c863f026e348404a8195013e318c62b8f5f031634441ab8f40813f32ec044805300c602540ca805f198a039c0818fcd00c2343472986150c7e04dc30e86070562033c053800d012e0a2416c83ab0d6a018c5d385e0812b018c02f8cc501ce040c7e680611a1a394c30b8639005a044c2418d2b00c6006c006840307c6349a029c4f3012a027c0448cbb02b6033401680b7016a018c030805f00a6019430a863f0c9206b46ad8ce71a0e1bfc0cb80ed1ce20c941ab839d1b3906b62038088813f022465d815b019a018c03081ad013e06fc0d88c6b04c631d437a8325038a0ac47408c7c838b02dc05a83650739) (ReplayFast.packedGroup 6 0x16dc2048e310aa6006c2fc85f306fe16fc4a38704929b0dcc788894d154210242db8e310aa6178435a81ed075e0b4c2cb494d8b6e3edc4a6496b88560ee41e2848d06c1241627589050b6e1c7c3868fa909463f045b8490599aa2d1a43bc477091a3c7421dc3b9034b01341f041a386c21d2c1b98477097a06940d185bd10ee27ec2de89c108ee12f4275817912d6252c11385bd08ee1c7c6fc86b7087521de1b0874b06e611dc25e81a5034613ac55d874b11a616f423b84bd02f224145bb41a382f2102447684eb10fa26ec4be8ea7136a1c7c3818eeb03da1adc32b81a10346040c147849307963d3221dcf4d13220c5a0d2c37306c221dc21d81a506c21d2c23b84bd0b6e1024006871f0e1a1adc4658c2b1f8209ac24683cb07b63d3474782230c6a0c2446ac2450a060882465c4a309d6232a0d2c1a511aa16dc23b89b091ab128c2758aac834b16dc23b84090e3e1adc4e284eb0b6e11dc25e817911a21c0c32b871f1bf206946338317062625142d1828f1e2910ee1b0874b087616dc38f86b7144e22da21dc37308120d8423b84bd02f213ac46a843b0b6e26c221dc5b71506242c38180810cae1af421d48d58b6e0d8438f87030d6e195c35e8a2708ee12f40bc840911aa2b7c4dc894490ef16dc1b084770e9625ec43b89b189f21c7c35b8f0d0a1525ee1b089b1094613ac4bd49b18b6e1c7c35b89bf1362289e23b89c59ce612324d8c4eb136126fe2db87030cae235623b84bd02f223524dcc081087710ec0d289918796040c249496b8b7a2416381865711ab319c468c103091d233e23b804f072b012c24943618a620e541b0837313222c7466a8b1f1f523bcc46a488d8b7a3c8243dc3891b99143e2ad8f6d0dde3d721b0c531072a143c4678361151e0e5477989db1f522a3427e85c515160dcc626890486c3143c467839506c20dcc779840911a23bcc7d4887b12d610242e289b90aa622324dcc5f900360dfc4a3496b88523b642df85bd1c262bfa4a3cd0d05a6183630685da919f251c1ca850f119e2c942de84091c62156c2968b16919f0e54467850e928f0e542878b1119aa2c3a475c30306dd233e29685bd10ea335458c48758b86384a287c987072b14c427583610a1e3ea4779839510ea16ec46788eb173628dc6938b6c91d7143c1ca88cf1de63ea46ba88e396f63f6c51048cf928e2e4243ac9b9138a26fc7ed896a872b13ac1ca465f88ea2cc21cac50f1de63ea420483950b9a0dd42f985530cbe16ec71885bb119e043438c85e10dce1a4429c8c5309fa289a32fc5cd0be6154c2ec8fa90b761024475439590ea0d84287865f11c63bcc7d485bb0812006c2a983751c62233c0868ff515b1006e21683b9003601ec2fc8395072e03042cb80dd088d238e2dd845f1a1a17e4169837f1b9a1c1243ac50f06e63bcc7d4840906ea238c24b8874956b16ec700465f86c2143c214842b004a00546868ef3017a052c056826304ca2ad40b98207092e197a55ac375026528a61138de293f721ac7db88d293833edc48749b7809e0f8a4a7c2491e85251e24c8b72924702040d3492181b6025a46ac92313222c2c58989fb163a089c2e58e6091a33ecc5874869844e31f236fc5bb1e810d864db886906c23bcc7d483731fd216f44e085531de63ea420488d518960d9425e8473128e0bc449088d1161213f436f4921923e248427c86df8b961b7a4a3c40911e623444fb48d58812223646a888c91f3061c1cb84bd11d316ac2fb48d58b7a23444748b0891a313e411385391e4e325a446c91f124e248427c8fc11df214e243dc9ff11e627dc4fc84f9044e253a434c361136e27042a98fa9081226444c784fd0a721bc43868fa9131e3f04298899486c326dc1ba8ef31f520dcc1b088f910f621a446888d51fc6223247cc9c10aa60dd420485bb1f5238c4467c5bb119e23a627e8e2e86c326dc1b988e908120d8477988f90a62251a4d9c4f7129f170c6dd4947821a3ea44a382271bea2e6c51b8c530d1e1b84799494792b213ac4a348f9821a3bcc7f88ab714522e446298c4b0d160dfc35783ab03ca07b42778b7286c316ec4e085531de63ea44d98c4b06c20d9425e847311f2253a36fc6df0a71253e7188ab51f1e278247ccef31f5204342dd8e311ffe3f544a788f90d1213f47e7c2f10b96169a56ccb8b145a13f456c8c52936716ec71889b2938317e42f985ab06ca12f24d9c10d0b763fec7e78a2c91d33ea447489b9137e14c44e283d500b923a62dd8fa9081223a42ec85cd0be6154c475ce311fa123a67798fa9081213ac471c8e312fa12644bd48e391c616ec38f86b71c021c2c35788e9136a26ec4e08eeb03da3ccc14583ae91d3176c2e184991365238e47688e911d63f6c4714e1b86fe386a7dfc70b0d160c442d18dba936f14c41b9850f136e261c57d85bd123233547db8b0e936f265c58f89291f7e2c4243cc5d50675219e05d82008a1f3fe44db837310ce21e41ba887b10d2236c11383d50a1d21e61ba88d090cf3fe44db83731ffa0dd4204887910ce089c2dd8ede90cf16ec435886d1c62156c295886690f316ec43e887f1c62156c29588789ffb0dd429888d29ff326dc2758375093222d24dbc9b71bea14c45a949478932251a7f8c49909d62dca4dbc373136e16ec7fc8f5f1fe204342dd84090e3e18146fc86ed18a6)) (q (ReplayFast.packedGroup 6 0x380438f86af1bf227041d75087811a1042842c5cd0be60b446255083807e01aa840c5d10af617d283fc10d1bd141f626784ee9bf7387c6fd8de89f8b0b547ef8fc4a0f739a42ed4f098ad63c2283cc413097541de26484ee8d631ac481e5075809201340dc50738a960b1c294507180ea01ec222506f80ee01ec260506d827e0cea835c33920d3091c75050678b5616b4080400181920002832c15b029e2f6a831cea1066941862d885a90671417e1218220a0bb11d424447f1870a1fc282dc1e3074528964fa8a24947728ec5635059a056165a82bc2fb1e75415620884eaa0a7159c2a54eb3893a2a1a287c40b0a1d361e14583a88ac315842a54d5d9cca0a2c7594d2f83aa40cc1034c6d9aee36142f28d86977b2ef46ae8c6d052234ba823c07b208d41461c0896e85830b04141504f85820b142a5504d858209fa825c1d9028941261088284a08f0ee40145045877234342124a53894612745295043817e09fa820c3c508493b9e19d8ee7066d251e4a38b3093eb128c4fa500181524002666c5bd199940fe16885869e2f172478b4a3b94fe0e0451d503d870a0eaa7fecffd1661409e2ea90290b69407680e90268e731ce40b7503b85e6347a633c4a318cd40e6547838514ad40de19d903581f616d2819c0ab01520e8a818c54f0ace09fa817c2ff060200a2814c305205140b64a58497124d40ae05580ad0b0d40a61838028a04f29141c689e4a04b0cec81283369a27344c57a50258592077c1d15023827e0cd280cd019153d046e6d980290236123a810c38507122732512ca2513fd2a265448a8f092e2aca544c49d1511407e1c2835a9c5f0e044054a3d892e38ba4edca3d071a276a80ec389070a2762079c0f301ea16d280dc0ad017a081a4e8c2f305e227424b8c3851989258e4b1838d12e1406654384a11019405e26184eaa02b11f4213501395f61284419501195fe127c41b4411888631dc2088ddca01f1274254881ea01b246425087de99cb127457d4af3893a2bca671c2f1044e1446288831097c333945f083fd19c5402e2d5848ca01302ac05483a4a00f01ac1345005876e0fba801c4f90a71382622f8e08955b0b545565001815a13727ffc3890e4e3312785cf0b0be53ff623a8afe9ff7155433d49b9937214321b6c50106d9255e4ab80289ff30f642494ff582063fca331c6ab0cc53fce1e584949aeb0bc46ba4ff1846208dc01446798cf21aba7cac5c5140d3b7e7ca8da88cf716e470087191dbe1be4373858f051619ea760cec10cf5389606b858b056a38927f4c4a110593df60f78e048def3df437b4fdf8dca1b7435a86f907523a3c2c74e7b8b723d2a704c07b1cf52df65be8e0917093f562618e508ddf19ec37785ec9fa30dfc7a54fcd9c021abc04f4fb7898a2cba6bac2271ae93ece08188be9f5716e4700467b89f214ea14bc2270cf60a5a7cacc970cfe1b927c7c2271f293d762de82271e871c7c6fc86b71dd70c442d1850c9d0f3a1c2c94db185aa36c477583a895070b547a58e0106fe1be45418dfe8d631ac41894f4188ba135a793cde11e9938ee22f8a6308591b3636685389927122471d8fa0830b06146494437881610da790c1ef0fc13c7e1e183f29e2b16e476f4eff88d610da77cc60f1b61335666a84c09dd7183c3594eaf8aa6130c7f54e9b8ba217d2747c55306fe37fa739c40908811bf616a86fc99df0b546774e61893e20b2717c4a5103d384e2618c4a9c1315545bf4df5815a136a6e9c45d084d36ee2618fcc9b4316b42fa460d85aa18326bace9b0621349e2e285c313f106b62e481ac944b125c5124a8989462a224fac49d13e93496692849709462bfa692caf5093a2cea691c145066934862e2896699ab117426d4c81894a1faa633c4a91059138e2718da109ce3492271c4e309c2348a626c2f1117d0c2e184830b005130c62e289dc85030b041404c2b8b8a28125b8c0bf09ad2c5e61884b095bf1c9c2f340b988e6169405c4ad98baa3fca556cfab0bd102e605c84928cf7348433d4a8d8aae14e42ce85e8951707b44d881a69507154c2c74a2785aa163a4fdcfc50df636c22bec5d10af9271670183ae93830a4418b442b877210aa4dfc2d5044e3aba4dcc5a11e3d006e275801a91c71314728401b8036268400d853113723ea47798b530946238c5b949b980362d542988cd516a526c62de8efe93230b8c1344905844e24f245fc5bd1c111a362dc8f60803714c400d4361820e079c346401b89d6006a0d1c5ad1db1006e45f89a50346006c4828ef31f5222fc1b0837508560dcc1dc83c50812264424981030b7a1c7c7db8df918a623f2482c8bf120a26921d6c4fd1715006e45f89a5034622fc482837506e610247d48ef3132216f41ab8e311c02154c357801b0bf234341bf82d313f63edc6e9894b03da0eb24c8c5bd11a6254c5bb8abb171628b40f684fd1c021c7c78a86af1bf20ebc1458fac92f7089c44649578baa140c2da4905917e24141b985bd081218143768fb70a5a255a4b5c04501ba025a4a3c4c51675241645f8b4491971c347e048bf917e16dc20488cb1c021c2c4ce8fdf1c61024604883db088d232e45f85b71902269a45fc1a312d6068c27588cb128e24141ba88be929b170459948bf8b6e1c7c3868e63117d232e4828375119524160d1896b09d624140d1894d128f) (ReplayFast.packedGroup 6 0x25362b38ec68f4b0f6c249434385f60d0c09083228f470b4c593431583ce3812169c94d219e0b4c4cc85c5140616fc2d085f50b862cac2f984cf072609241bb8341062a20ac3d287a3099a0e64060806903fe05dc0928af2862b0bec19d892b14b60dfc2db814d028a40dc27f8d1f16590b4e16984a910550b4e4a690cf0b8a280c2df85f50be6133c3d287a3099a0e6406081ff00d20d1c169810302ed0b4e2e2894d219e280c1a385bf0be6133c3d287a3099a17d41cc80c100d22a4c2e18b2b165209241bf85a106261a2c35783a905a609a41118314a1a3012c0208172a19f170459990cf21a22c9a86bc2ab06e6385422150d5820e22fa869c3b9085943462bc857b09d6133c3d187a5018212a427981ff1055433e2e18b2aa19b009400a812aa197432c45581071311432e084810b10e543264ad894b08da245a7f4cfe90942129c57a4f5780f611747ab4fe99676126c57f4f4199be32dc0a88c1c9047208c41b4c89804a10925eec1dd1e812f265e48c8902be2f725e4c15902a62f22411d0c91fd2208a864c499103d350627f8532974b2e946a046fb89ee1bea1dec3bd0a913ed68628ced01812fd67da8bf49eb709b427d4d1783c6136a68ac41b0a9d343e0f382d51a2a345c29b8d0e903316c42d4833690070b447ad47f18fe220641c4838d10051c760ce871c8ce3039c1938670a06b06c42c2845f0a9d14862908532a03b0edc1534f3f8be2400211ec327047938be25e842c99ef0dcc10b836e987f17cc2d4854894f330fc53c4bb1802a01aa53cca79176133a61e08492878b152c1e24cc981f240d2661c58b05b518ae0e082b30c5530fe2038c3e995f1c9479f4ca388ba0f12642c141067130e614586f294f3099c61c451f8a3e33a253accf715751c9e3938a79070228d2517ca2f157a0e0453a49e1990a27841c68a40990b0e241c289d293ab1c9c1c4838513a920663f88e2f10311fc63f8880097eb2fd40ac8cc29477407451d4c4982b2057c0b08c84988b3114147828b18913116622828d19912a3e547889f021a25f2004cc3b195e00246514caf874e0024657465d8cba2e2a09ec1bf0279431e0738686a18b133476c4e31809a04ca3f9c3b907c513b60fb84ec8fe31fc43f94d19844e25e2637c0fd0315313e5008a5907022a42533ca6714220e04550479586ca40ca3aacff106451cc6009802707c5082639882088e8b1d143aa479186863c4a3c5c2f90702347a3bec26d0d5b0b5435647458e8a1e543c8878b0efa1e0e136807b00ea01e403b808118de313c205817d0f051b3620586cd095d32c62d7854e98af16e47184c3d9a32055466c4bff82a232c2358c2f30d6118b6227862c938b07b44e24bbb8b7a37325dccc5718792ede5dc8bff176e0a2c5dd4bff851a0a3c5ff50c3816202bc1ce4c0d80f201dc1c988ea97fb01ec03c854e97732ee45fe8291181943067958442861b009c012830ca17f009423e8c878982321c25d50bd85ee04141894f4f81be3d3a7dec4150a9104ee073813a9ecb17147b28fac8623168c1884f8b89421faa7a4c2271f793b7e105823f856208fa754c24b04d1350e2e2907a960f23340868b0699e312844174ced83fe13ca64dc5d5067d318627f854a98bb13fc2b7854a98a309b476f4c03873605121e2c3c5096a10b2560c3370676077c81b8144951b16e46f0457f898215fc25d4a4385aa163c1d485531f1526e611389b893c7300c1ff8d428d07004c75440cf819e39e216cc0450139083617a8312805f033c157820d005e0a2c16c868304511c761d382b30e391586026848c89f70e3417c835a879b13fc2b0400993c633b4628400585220024002866b0c42199c0e4822b09f60f3467549e3833a3142393cac114860e344f145e98362160423285f68b370b2c14345998b321bb429c8a8d0b361c9a2ccc72f0c0a16642f446ad9b5e0e043564c5598aa066c0cb8c6098ab31540ce8cf0987b30f465481991935314662e819718a133b60cd8cec8b273d242c946858cc21a127dac1611f692f5e0b0815717ad335e011812a97b72f6c1ff8cd6804300841f0402b8056020a85dc0f3025542e610e827ea16f117431250b583c2123c23d8144a16712ac0c643bd877a0f82858c21d1be52f4e0b0815717a542be0f284f2a15b062c832c01121590d7617c835c990f07740c5414983c205225e3cc8720ca2f1a856c02507c1412e0138025061a1c9207bc0f7209542ae85581ef03da1f52855c80d03d222626e9c3b91ba542a620d84c09f7f132425e49b99f7e16744dc4fbf9f7e176a853c04f04710f1e2d784bd09820f1c6e950a588ba1092851d00d12691bee2c686fb0a1542867d5870aa13f36cc246509d9a1a15942a44e27844a3992225c0d70896389a84dc04f208d06ae0e8818a802f06ac0e8818b002e3bda301c3b30076180a84cc1d50745060607481bd0301087e141827f043e1522643c15b02aa321a84bc46d1c2142562b1854a9e0313fc7804faf897a0be47d7509388121522848c2271e65423e0868c52a11b0bcc1ae508b821a22fa7a4cf490bb542260a783aa8b4f0bcc2d3432985f20e041944671841619c43254061829e018270ac5451c29072606481c89d4f16f4753416381de058a1a5c5cf0695017e2de805e8e2f016c38b468780ae1a1a777c2c51ddd2f9e0378be69383)))) (q (q (ReplayFast.packedGroup 6 0x20c6b7904d1ac20a3c42e885f10c20e047a88d7a810732dc63c802f06f20dc401a8323060206ac67f819b0b5a16cc1bb8f131a76337c18782912272217442f8861019a0e040ea8d7a806b08cc65b802f19be0dc401a8d6f053609346b08d51010603fc5d38d7a81ff075416181d9073a0bec2e9833a8107096c7a04035996e31e4018806d005e337c1bc8371061e032401a8211058e3d4c6f982cb1aa202ec1568d7b1b2a072c193808319fe066c06680e71d4a38f2041c02f196e337c073837906e2063c066868708a6116409b403598f232dc0178cdf06f20dc41878d610106066c67f81ab03a20044012818f019a04546b0828d196e00c40648623010e10bc187802f0106066c67f837906e206ac0e8818f004a004466f805701fe362c0b790f3039a364c25c8d91006a0f846c1416f88aa113c09bcd930972364207fc0fd01fe00946ef8ee908c20fb208ac619022a090460e41158c7631e401880e7022a120c0e880df040a13ac01c84b91b06110c1ef40cd829a396c7a04083851a032465b803119be039c04186230c76054c088402f996e337c073830f175e34740a781bf06ee00bc63c8031033a031c0888e370c76188c04180a7019a35ec6e68089051a3582053c3711a760c8c733828f05fe35bc8268d60805f0ddc68e837906e20c3c7228c1d005a34ec1918f1305fe029c05580a901ba09fc1ce8d6f1ac235ec1d3802e814f0ddc0168323060216b42d98f131a3a0de4722816f196e337c0a78371012e026c3d280492266360c09b819719fe31bc0ed80a71af617dc3f8413786f21f641ea87d2805b0de4023802d012d03360e080e7022238dc31b83a70c7e35bc09b824d1aa100b61bc80db1a3a32dc06c8c1d02b600b406e8d6f01860dc418780cd19be3bc467f80e9032e06f40888e370c7a0e9c30d8d7b1ca60cc46a840cd81b6036468e8cb7183a018430a802d019a056c032513981ce032401881110c6e18ec31f862301060a346b082c72162354409b8d7aa1e701c4157862e923b43cc48e47298e52331289bcc67106e129459d51358b721782899c44302721102898c37b117938d689684f71c693ece1798fb3092944be2de8de0a16f42dc275512d89ee3e7a82fc2770a0e417a895c5d3099217da894c06904d142061cc9080a24f43ac294512584ee141c11045eb8b8e13142f547ef86fe381a34dc17d0d351fa63f484a5093e262a3f4c7ef092e1fa288fc17d06b91a6e1c0869b06b936fe2db8dbe90eb16dc43a50cb88123d862b784329cbf16dc7b04021801e0082030c63f00c1380e22f8424991705f472f4c5f9c0640f25e5cbcb02b2322a5e0c15717812c5e16883a292c3317c3a748a1803a04aa099c025002a04ca449c37b1cb5220e2b9843291032584440810d139520863f68892846b08bc11a80288fdb447c450838d1105194e8658821021a1fb20d0c1a10caa194c6fc86c9162d448e06d82009cd3079c734512187120e144b05051a0a225d288ec10722393ab6080836c9cbf3ab472f435d87020d7288fc385070222426b5cd7b1ad6162c6bf511d83ce1ac2517c10d145d446e0ed8e40a2330a1c1555117a0ca321a631cc6305552e0e24b8b82a17f065c81e4a2f83da1ac24f0c9e1145d28461c2908c8b8317142e08a10a13304640918028847b0af411e413d82ae04f282bc417217d00060e3800085a7137c16943318662415a0ecc2c3213106060cb8180832707640c95037860e40da712c44d1c4940462dd821499d3403c80848f989a623e21dbc3b719d144566ef84428eb315242a784630eb1444e2db85bd135d2f7625c8bdca22304ac097804d1e5d00ae146802a8c67015c0e58632a21f01241dc843f07c134a60648d289b4712e46ee4c27984e30a61ff83fb07ee30a2613cc27080a10046164c279b46101c613510d8b5216c4870510b8ab23dca76cc4d11db144261a98dd0a20f05141a5814a8f671ecc762848e9be30cdc19c8df119ed44162f2858c862b16e418a51038b7213dc6f08f9e86530ca43798daea203023c20850d587ba0f8c0248442987b0bcc86a4229987a3052002c20b00b20a44019806d0cd6001431086670bfa399c11482f7020a22fa601c5d3066e300c19d50ff89fe140c14350fd9602128441c50fb8a9e1524730c2cb0b091bde37b858c998f156437d4a3d947a398457a4c47836a080a33ac0710ce931166638c45188d3c0e166824a9c3f05f40f383811c3e3c0c1ae50f98b560c7c2ef4cf399e61b6a87bc17d06b943d62a9858b1f2217ea879c49712313d0e2de8f429dd7089c36e868b1dd53de627a859d1ef2152a68acd150b5e42a2878c3531f0134d674f854e999734b469a832719952b461ea83d315a143be86685091bee004c095451185e61442876c5d1099a15e42f950d388ba434a669c18b0322077425d4131809a04c41f14cc780fa3114663829119a543ae1e183eaa1d3004c011812c90cf02ac43350e7809a3afa872c0491d7d438e2e885f69c8339042fb505783be0b341ce462d80e618b27b7c0a5015e08123aac34d024a123c2d9847908f61d5229dc53b1ede0d6a4abc2fb20ae255a078c0f1031943861e183eea1bf40844ee50dd88d63a1a86dc02704fe0a141658258a1b3106c76950cf8a0e3452763c46d0b1938362b185f49a870e04596c1e71a852bce7d68e0d1d01) (q (ReplayFast.packedGroup 6 0xc0c0f081dd19ee0cfa89dc1ed174b02045d251398b7233aa7d4d06500190b967d482e50d31449e26b8e40a20317342b18e0d1fd6078c71ec563194a38f2879c4cf09d90b8626682e0a1d7150426480389c6f38342f98e3710c143661e5861a8bd317a42fa50b999da030277dc125091e12542d983cb1df60c8a84fcdb3091d1a8e3518f0e9d4711dc78e8fbf09923a8a5b8c1250f210b960f18b7107390b7e16f82e50181373e0558dce8a37148c28d8ac0997f17e40ea827297e302b405e820097af2f5c5f88159197d2fc65eb8bf09f1f0bcc7c7509b899e17da84cd04b07c141ce1228f98861b0c3487550478b5e16cc893409b81ba026a248c36310c100360068490819b003406643df801a0f7a146c00d051909be006826e849b00341264235801a08d2817c00d21311d6600687589d1300347444d35801a34d23aac00d0ea93d5e0068f5686db00341b64957801a255a7dac00d1f692536006894c995f0034657502d801a426a401c00d1005409e0069026a053003484f4f09801a3c2280ac00d208d046e006811a9fe300348174fe9801a40a27ebc00d1fe10c2e006830a8afb00342be4f9d801a3e72741c00d1d053d660068f589e8b00347a24ef7801a3bda0fac00d03e937660068dd8818300340604029801a00a26d9c00d1b653d462b182791ea13e3612e85969ea321842f94eaf9c223abc7b9435186a237427a3c0f706713cde2648fbf202a12fa785cc711a493c062b1841b21b23f2410f85a91dd30b247064ed59bbe14a2766c5630da217cc2d585a90ba612f479b90949d8f00342e98f0a8a83158c2648bff0a821b442d585d3212a3cdc7df4ec185aa271229dc26d0a753ae677484be85c3003464a84cf05c2165c2b191011e113ab60fd84f29d4b16b42d882ff1d3f38346f990948b370a1c2cd82c90be90cf627584f30822036c19e9133002a3772747c4ff20e5396e1c08e069b8713e433d8d1f1b86154c7c64e5980920cf2729c4871b7d38f600690c51cb138de164821f06d642c2430ced310c24252391c40b0e4538a603e81b886d716ac820836b1da9373627f856f0aa1361e7b085329a7b0f5c30d4cc98116110a2a0c4c90b5e16a425d854117fd32ee2da8cab801a3a7a638c4c909d531be0ff907698cb15bc7804bff899217ca5eec00d04623fc4282828c96fb2f742a44ac5944e3eac37c48239046027a430c5052149217e2b78fa690471acc3078a2690430f6424647ed999205123ecca8d1e651dfe1368ec08d0f2edc0ac8c448c9316cc24946458702361c6d7463f89ee017a31ec37f0c7343d476346379a72145469e461b8b7234c230cc5b3091d16662a4854f059642e225ac3cb1df5115674783a888a70e4c70643ed87da066c0cc8caa87db29e40cb8c6487bf01dc65d40c9819231e406b8c70819303240658d6e86d712d422e904086b302bc1b883a28663155c2cc42a58b7216ec587429b9fd2208a146c5b504df11fc23e802884b728e4562838114f909362d78eac848317d426e423389e6075c27541d98916375a0e3c5cf0bbd05fe05e842482df0f4c77f414380d207fc07241379b6a2d5a08acbff182904467eb836e81ff2df45c040f9858e38ac19b40cf83960c9c322823c819b01e43bf40c583b60dac637408390421fb444b403980360ba201ad02d093a2472017c227193d00b624e891880570754102400393e21fd42508a0e800332dc187837106f200bc7788cff01d20ddc00183251e2600b463c80310336000408886370c7a1924334802b01120cc401a8d608057066c074806f1af6071c766826f1ac212ac14d82c71ea60b2c6b78d51017602fc1568d95000e032402c80a309ba11646c940019de233fc0cd814d000234740ad8261183900067788cff03a6376c4338201183a3d4c06180e31ac235bc000802b1af6188c198866d006b38a46a8400386ee0de41b8802f1de233fc1878cb70072008c01280f9064600b463c8003029a39240a68ef119fe066c0748d7b038e00d432780831ac200046b7825b02be3072041c14d1de233fc037829b058e3d4c1658d6f1aa20ab46ca80c900b2028c22c81491b2500d67788cff1af6071c766817f1ac21fb47a982cb029217e2001c19b006203a408886370c92000c6b7829b010635840ef8ecd1af5000e0cd80e90062044431d86230c6e19240648035010a0a342178d61058e3d4c6f982cb1aa235ec6ca8059038e000c22c845304de364c6c884ab214900e61bc8371005e3bc467f8cb70072065c68e80a783a6052a01cc02f028e05341bb8cb706f20dc40178ef119fe03a41878039064600b463c8031022218dc324814b017606ec0ef8f5302fe35ec1ac8d6081070a6c6b08ecd1e8e35ea01cc377196e0de41b8802f1de233fc074830f06360bfc69d8037022218dc31e86490c3600e463c8e45183a033c6b7904d1ac23b346bd81df1e8d00e665b830f06f20dc40178ef119fe03a469d8037022218ec31183770072029c01a4039818e031468e8143183900d6074819b1d7100be0418d6f006a00bc65b8cdf01ce0de4187837705520cf47228d3b009230747a08d83019e185c31c8038810700d40178cdf06f20dc465b82a506463c4c1bb82ff1c8a41347a08d611ea235ec5d382531aa100d6017837906e232dc63c80351a760c8c789837706020bfc0d58cff0336) (ReplayFast.packedGroup 6 0x2ecc1fc8c5514f232340cc8c9897a3189487d415b82a2056c6464bcd979a2f42646cca707f232a20adc15b02aa32341fc8c8e8def172437b5159804a0f8a8abc2830441454661183f5184944f62918268a2570fec5f145519bbe15427f6cb9f1722236c53d913d16d93f768958c0497c32f847ee8fed17c544f62dc8c8a981305646674c0798120fdc60345519eaa1542895cd4d07fa354281ad0350a9527364e689eaa2470b2c13f4d7d8a96153403d8caa9ab701341f14c0b9ab6302c1fd8c089ab70ffc2038d5a99c335f467083271aa543d658e83d115dd04b60128015025942fe2ea8e849fbb100c1fc8ce68def155c37b45379b2a364429b8d609fa73f4c7ee423f8416001411f4b5996b22ce2856cebb1eaa3faa724ce49204f05242fb453b90621f7c3fa880509fa155429d4fb794aa09b448f4b599f6e2d6239dc4a90e753efe27990550466448a75cc4a9105d2ffe254884e884f426c2e98c9522ca3ed20c5d09b0ba63cec2648bff1d72117c2138f37004a062a79dc393225531be84d90ed210231bc0604dc39e760db48134abd942242fc6f441b3836613ca44ec2cf0be9000e0018fbf1e1d000e7bf889d00062af4787400380063ab46e14abd8b42221c690908b13e12276001889d024a2af24facf7f13e93fd68bd8f0e9b873c3c6e18fbf805a45ea77ac37f21e937162e085da9b873dfc44e89f4957b370c24a4a4189e606cc22348e985c213aa3b9ce890b2d19ee247817702e611ec0fb814a8007000c7bf8a0a894f0f2c34640039efe1fd47bf85d9000623a47bf89dd094e221c50281e7140e1dcc2db8a911e1e38043818e050796167c8bd85c10d5e195c367837f1e5e12542758e9b075e1a6450181030986154c1598a0d1b8a12bc20681a70cf605ec77a48e99efe17640018379113b3dfc4b38a9106bf3fd46df435b913a29048b7917105f20d6c1af8abd06fe05e40be8aa51f7e13244744ff9971e2e1c7f08b92959f2c4c8968ace9f9f456c0964f719ee20dba52fc92f1fca297a7afc5d90a653d6e1f783c109190e461c8913c8b4f16f42d342e189920b821e2c45d078903162d680c483b30eec0ec4c4782da311a152c5b70549270623c8ff88e2f16f44e0467180b219c2316c05b0c5900ce01987168c57034c3154f25a2b22d32477c5bd1f9d180e03986029153027c4774499916a126445444a1949e12844024efb895220ca694c245044100b61bb802c99cb454c21380bd026a455a062c5b3018a3efa40dc3d507a6206a5c2c0bd21591e462e887908afb122c2be402d8a5a00b2523c5b308f611e47eb8322939b0f544f447c587aa0f4c523450d80da34a2016c02d0a1a1f145a185b719ca3d7c57e47c5869a1d5477d87c48a1b273417d85d50682092419b833b03be00b40a28ac101de13d478982230b6e1814370850d16852c5e4a48b8114462e147ad8a6e939b00b48c18f0e8f230db48a8402d805a273479282fb0baa0d0412483370676077c58b83710f2239bc0b28268962f0d0c1a085d504920c1c17d833706b20db419d81df1fae0f0c1b88b1686b302c41ac4b17962e14a2792c9cd005a0dc417d85d50682092419b833b03be39bc81983a3017e0b447929047064217648c54f2586823c4c84182689cbf1274580402da31a463c2db849d1d6600b46728af705aa397c2008f24a31f04943aa807500f612542218020a31b17444e682fb0682092419d85d9180603bc07d918b891e33a24e6c37113991e962d98ff90f49290e23b84c91f7e446c2fb47118e261ad4388860f148546262548f7f0fe91e9617f906d0f4a3fc2615cf0f0b8a30ac25387f49b870f2c54849cd8b6e3c3c2cf85a10b8a170447a8a0b140e370c4e64a918b6e1c7c78786b70b3a17142858a0694b32c7c52c8a911fca24a28c3c1471d3a11ec2475185804a109a4c5d187230a262a8c3c499130d461624c899aa30717145064b8d8aae2e324ebc2f113ad460642787f9071220428bfccd902b23052080c5af0b6216a4080917d83c2077c2fb49d5803612fa393c9d50e4d45ee2e1917a8a770be429d517b8b8a28228bcc69d0d6a19128bbc2f904da05f41af5175a2a63c72062c4c9018945ce80084ee818b03142fb517192162adc7ad8a40a2df242c55b826d148145b624e8af694e33e24538516ba2ca174c84d8fb4a2d3170c4cf4c85873632124abc957099a13aa8b3c5d3067e091c2f45165873215b4003516384de12ea8b0cbf109dd457e0a08334a2bb11748994205815a02f4102515b9bee03ca84dc5d30736426a678ccf115ed456657c84a11061455e30e845d22a543be87790baa2ab087c2a650ad9e3242b430e515388ee15fa8a8cdb30b6937d60548df4a29f11dc2da514d807e124a87fc2c921fd452e1cc80c088fb11f423f8427035612fa8a4c48f20db04a4836502fa292123c24683d9205d452623c8db3205e0f6c24a45018a0614027a3c4db03ba1302280c5af0a0240bc2474cf786061cf47a38cf6a1cb110487284428ac315842474f8b9f16261a723c4771c8d02d605a8298a17343b48408956900707fc401506d823a00a24abd0f3217115ee2ea8249068e0c1c1a18956860f0c1c83645798af615e40604e47919e391a8a3c0f719350d0e11b8342a28b108c2a45143824a3c728a0c5710ae6030276aced5086544fe10e8284a27b))) (q (q (ReplayFast.packedGroup 6 0x3c64006847908f606440598f6f07e60984041419b86ee0dc41428003073e0de42978a3b13d625846d9800d08560f848328cd31566066a0bac37701fe08dc118832106e20e7c0ba82c505de27a46b28527993214142a842ef9dde124a162c3e120ca40542828d0682eb08dc118832106e214bc76484ff1a4a003483290150a9e220c6f540ff858a05d419182ef01fe32543d285270b5a177c299452786e2000c1bb852f054a31fc51d871f128e1adc7d18b82858b05d419182ff0b6203fc64a837706f20dc417e85270a760b14574854b209e2e3229dc0ff192a05d419187a50a5e3492293ce450086111a23ad13d0a9508a6827852682eb150c0ba83710452040c07f839f06ee0de4533853b0796356c82b90db14b229bc38f86c3091211d45958d31165114ee07f837706f22c7c1b8854306ee0666533839f0e4d05d611480ff192a0dc41bb8379147a045c0908cab02ea391422384191ab505d607f854306ee08a451e8121022e252464a8cab04d20664827814b09b205d2114c54301fe0dc41cf837706f20494094811d04063a745ac8135174208a4419853b106904d6722806b163e110c05480ad1bea0f6424581351c5d2e863f88e9d04062fd25acce9d073e25245338ba11c8a01ac1328443159a37d420d8d6b16b12e86134896b173744547e94b1f9c8a111a4a4cdad191a35f416790348a8714bc58f416f92d6111a07fcb9b0f4e0de41b88b9b0a5e03fc62783dd0a8606c41bb839f147a048404e87270a4a2e141f88ebb07de02fc2718027050e25240b78a1c8e4f2f341f883ef017e02b40138ba081ff1c9c1bc8377024a080c5cd852f0a8606c41b8839f19c243e426a848d09c60f2c80280ff1fa609946b5472786e22e6c29789e10e4e16e438f86b71f860f2c570d0f90919150e5cd85430f4f0c8c2d685de8a872e6c3d383dd06e214bc533839f15c2150c01383ef170b2e145e8cd9b07f6365a5c2c3f708023672570c1171479150e5cd87a706f20dc41bb852f14ce0e7c51e81210a862ba405d80bf1b9e136c87d84e308122ce45708b348f4f0c741b8837906ee2e6c2978a67073e04a409287a7004e141c34183ef179a095c0358221015602a40568acd1bea087c09a861d08491e9e08e8129024a150c5fe855115d241b405580bf16f201ac5e88bcc8a8732ac2a180791af910ae2158dd3170a1e9a4f5cd1f13d52e6e58f83230b66123c6924b1f9a4a049489b4aef95de293258dc3c31bca3c7a588cb7b1aed1f4607280c0851f358c69f828f18f50b1656682c517420b3c13445838b061f42585c0bf1d851f4603c839f0f9a1d7c3c487d10f9e28ec6b34aef950a27bc48b8fe515dd29563468b9a923f29545888b0b1ace247a52cc39f14de296458acb1f162a2c6a7dbc3d51639344e1118ca698ff29cc5cc8a2d12a631fc5874a599c02178439586a514b2344c2f64edb8a0a106686d84189a0f43ec05f8ae8959b02ac05685848a8706c4655854301622b32681ce011bc61cac58b4b238a0a323a162c2c505d9296652c8a0094df16e45374a6794ce437c1c69021147d2c7e5918d07163d340603481ff02e90a266108c7b1a020a22627c9e113961c9c5d4c5b907aa34c2590cb210aae2c925bdccb91a062c3a546c00314762a3252fc71f1db62d4a1adce010bc21cac3528a0706b6297c7fc4b139e2a378c65383d509ee2c4a58bca73172a2aec5cc897117152b3e2dc871f1e2a378c35b83d5159d2bae51d849d1395276e3468b529397313c4ed83850712272a537c5bb17523edc58546bd8b721c7c35b8ca71e6613e45bd8497159d05be2dc85e10d4a1c0c35e871f0d6e2c5c537816f18f63f0c6cd868d08622baa570c5b90e3e1c0c35b86bd02df05bc5378fc315c12a365398a2d17220be45464f89804a108c1378c869ef732e47a6cf331e9a2e6a6b2c2611799347e1ee8da71b36359487a8cb91f6e340e1e883d515cd32e61e983d515a531fe7c48b90951b29cc68f8952928f2a34493419b928e13546818cb918fe066c45e4ab393823154643841d0f4d25867b7896083d307a40f38ab29ddf16bc5fe8db299a33f6c42a4bd999a20ffc5ec4a8d963a347c52b49e993c21c9c54684f70a1644b41ea87c513d20e045404ea999aa229a670c87722a533666f189e099ab29344f78add1c3e2a125b9c9e10fb21c9a17ec2fd1fe2436c5b94ca984c2309a653c5b91c9d32661f986511e5602fc8aa4c8fa06215221ded01520620ef262ac02515c9066605d80a905d9020e1cf819901062f321e6c0bb015209fc1e6854b04963bbc1344ba185da3aa25c6c2c704d12d665ac8ce1141915461f890430aa12de6211915296e716c420c8ff095d309fc81a4ae58846321a1d6d003075a14e2566c5051afa37942c244198832153a538c555171929b666a84bc949731545cc4947928e2d6a4f5c95b173a29f451c8b211f122e82489ca4b13d62b944898f8915d1045608a8cd88eff1dfc4a84a1d943a29b45b989451ef62de23bfc77f145524461e983d5122129be1e983d51599252607f8ad116e91dfe5cb8b0d14e22e3a07fcb7501fe29bc4a4877f1701323664a8caa98ab234c5b48a73191628b2293c52704d12fde7f68a3697c3337c6bd83271aa12f365e683f9a2a20fe42018d9c979b366c61083fd1b2d056e5f0815b17ee053c5e641999772) (ReplayFast.packedGroup 6 0x199c1298d7114aa2b3c88181c884a7097412982c11a7e355c1478b4a8eff0dc41cf8377010608a42988aeb09b20f743798bcc8e73020c29882291a490f3619185b30b5a16c417f830108322ff42cc8029082a019c1e68e8904d236b4829824a8de73cac64c8027164508a60d982290cf732543aa4583a0e205ba114c1b3024a08a401081748453049424a41b3810614c467481b3045232540ba4229845206cc010817507b90e8665783228453020c298822909b2020c1b8839f06ee0de433d83a10b0611021d0c67b1a4a0e84722839f04c209943bf8c7b1a7e35c414890a2874319ec1cf8bcd1e560e841f9802716461b0e0018b108d7b11047958bcc8ca3026c04e8597179a00543284229892a06ce041853106f208a4356913707f213641149137063a0ddc35e8683036643047e946bd823a01342eb872507c2325401446ad825a356a33dca3b09521fc2114c0830a6219ec1bc8229025a13641b8839f0d5a14942778ebd15d635ec6bb83f51af11ab61b88379045204b426c839f15d60fbc5e6467b8452020c293c5311a4908a608e814709b22b841b8808302520e7c2938003147619ec11445278a4e0fe426c8371073e0ddc533848d179a11e464c467b84ca41640354527810614c489b44d98a5a020a1adc1d30f650a16119820109e5066617e8493046208dc7774115825240a207fc4d904d1020e07f808306e20e7c1bb8379022a088c11881990a4e0a145338a6f16260d6a293c199022a0c6c11b823101fe0dc41cf83770a4e19245338d648c933afc35e83dc8333045419080ff0a663e042474115822a06643d3453ba02a110a0ccc083022a03fc0cc83cb06e20e7c1bb83790a7619241ee8d5b14ce436c537835b0d1a34c45a4464986e20f2c1cf812507f2461c533917f105e16e46f08fa11f86214229dc37706e2192429d83dc8c930ddc1bc8371024a0fe42ef85a909e6219c81a84d917190a261478288833304543d3808301fe0dc41bb83f90331160e7958b848a773b6c6ad41158a6603fe07f80030a5e0ddc1bc8371022a088c11b8583054a19ec32483cb07c6415c29d8bf68c930dc41bb852f01fe045411185830cf61924220467b854a000c5bd8de31519192608a83710a5e03fc1cf80031476377c6b2458386e214bc07f8377077e045419081748a470ee4869916108590efe00180b10166160a08ac0830a5e0dc407f800306f2045415283bf0796148c33d83230b660c0464386488cf70f741e582a506f20dc46ad90570c932fdc3468a4a8a470ee46ad83e30022010c674847503ee052c0b943bf877e14bc08a82a506e203fc0018a3b06ee0e7c1bc85231c8a11145bd8d9918f617843528aef0862366a291c52f08822dec61084071b350efe297811506e203fc1bb83790a4639140018a3b073e111c5bd83bf17a1148e297837101fe000c51d839f1bbe2f3208ac0ff010614bc08a83f9048b1864191411586e2000c51d839f048a0c8c33d8301028e045441b43f98a4a13ca17ec649064509161b8800314760e7c0928e9d045345fc41b416f948e124a07fc52f06e20ddc27f80ff02de08dc361822908320f8c17e83710a5e2bac12242fd82de09841b8839f0a5e03fc0b783770d86377c57583f884532bac6ef839f07ba35920cdc17719d105be07f8371010614bc27f8ec906ee05bc19185b30b5a0c042cc819b05fa1054674806708ea07dc0ff9141018208a474744758e7213ba122c39f1aed066e1b8837709fe05bc19185ad05fe03fc29785350a260e7c1bc83dd15d611d41228d570336448c76a4245848a2dea23ac4ff058e148c2a54245a2da0f4c1ea8ac8833734fc6b186ad1872026c6b8416f81fe0dc427f837706f2091420c8d5b09fe2c7c0cd82c702de11d2122c3710a5e03fc575839f07ba206c1228d768d5b0a3c3798d62848b0de41b883770a5e048408b831d054a13fc7648b7b10660914110826b22da0f4c56887c512220f544e686ad150120ce0148f8922da0f4c3e283d5139a228c56a8c8b1595206e07f852f19d11dfe5bd8cf10952206a361c4ff11063d4c2a740ff81fe3b240baca47091d03fe1bc837701060c7419083711d921d5409480ff048a1dfc1cf81750a861b0a3bfc4ff0336122c28f84331f921054393c4eb1d2e13ca361c6831aed150e1b88a6682eb3b243aa832102520dc41bb831d01fe091429781748a432b9c4698b9512a62aec42681e705aa43720bac3cb14ce05d20cdc16f163e09a20bac4ff073e12342d58ed50a422e1207fc4ff1d9236cc28f854b058e09fc82680ab200d020e1b8837701fe088c1908231046e020c64a819b050a05d4297909f0a862c4c1cf8a6f03621dfc700872b1afe29c45038ff9156d05d61bb80ff03360dc411882850006088c1cf8a3b02ea29bc63f86051bc61b8464b8fb682eb03fc1188083192a08dc0ba455194e609b44a9453b9e4e2a320cdc08301fe0c6c11b823106ee0dc40cd853b0aa23afc35ec3e30b5210622a8c2230a86149c1cf8d648a8727844e583d519b114ee07f8231046e0c841e8ceef091d066e2978d25192a08dc11881758642427a041c0ff046e08c4190822306e20e7c1bb83791f7205d4142819b03622dcc04183dd0d7a1dfc50e891f08de244c1e88d9a81070dc41bc837701fe05d41908231046e3ee40cd80830042427a041cfb90926)) (q (ReplayFast.packedGroup 6 0x16ac1f0848c943b281c691833503c23bc430e49e9806a17047898649023a04a444b8423139632ac01683711dde00a44f48c8e8c93403c211c0350b823c4c17d837906e2225c0168343024a045c21084230833252465588d90832090c11086491c2a0f8c22046498b2e25ac3248446929301ec052913291b332ac20c80288847225c2e08371005a00d417d8f1306f20d0c09281170842108c00f80270486141c4a4854911b215943934949a14a2362211c8970b820dc4016803505f63c4c1bc8343024a045c1638d7d0842108a46cc4eb12c11c9e80084dd1bb2457a211c5650e4e2582163c2c71be6413446c833488431fcc65589490b5615fc21184210052090c110827b140e0cd432081411d1209a2503cea120b612f23f9c7f317f927b601484231a6927ae6be8079195645140144897805a158c7c6802d194a170401a837105f63c4c1bc821f112e04a408e881a912f174c706839b0ac617cc652916521d209fc769845d0ee5087e78985d31c1a32942b1916506e20bec1a18125022e35f446682c72162087c0138897090127a61dc848c806b00d401682290006158c1bc877f8b2e0bac1428c6684e7158c2cb82e3209a009c13945418ac618342cb85a9209a425201ac02d0452000c65285c1006a04940ba4035805a08a400185630b8217644f483710a8200d40098023004e0bfc2838d7d0646152413d82731a4a192452040358b8200b400189e906e208a46528563006a0c8c09081171afa00a486d877f22d9150611485411a4927a6016800313cf08a44f0c5631f1909ce85284250bf202f41394897994a3b3421084d31d1244a406040358b5a16c474f402d8b8200d417d802d112e3d7a4e5c0af06b22ff40a290609007047409480290e4a04522b8ccbd1e3a2de4836402d806a0bec2e08f5f0baa092401684ff158200b412485d509fe40dc17d833710f2077c2ec83790686272c1ac89cd1fae2f741e18d250a5215c48a08f3f100613c24e6c2fb066e3c4c1b88e6f1221272e27f82490baa15bc71c83c307d643b4692424f85f6045c12783228733174c1cc8247066d26ce118826f15ca3f5a4b0c5d91a4925261468243204a08824a3cc710535093e09f8307049e05ca48fccab119a16d40138dd692271afc38c4911867623663208268919b32ac0148a630a92153c2bb827e912f1754124802d09fe16d456081251d92291a448c8910a1200a42da848b20e10e868008284801b291c00685b51bee0e82448c3d914c61102441c477083615fc78e486d8ba636cc0068caf027e3a3419c839b031d20ce2e18b3e9037174c65585b51582090c6d94521997a1482405c4f70a31200623290fa8fe716bc837403586e200d23d3c755024a01e403d8cb1091d00d61148003006a175c7fa477f8b6e3dfc38f8f0f0d6e16742e18d270a160f5c4f6473998e208a22ebc5d10ade13fc7d38e9b0efe133c294839d1bbe0b246e640358bb20dc439c8a53006a36d451285d715111dfe1638c5c8e731704615812500021004548412788ee049c2bf46c388ee315465e82290ba213fc8a782ff22911af61a082290ccf158c5e14651863e3c72322d17b1fb117061a08371069a000c114843322f63f6475c44338ba215bc2e084328c1b158c71b45d78b8a0e0430645c19bbe3a3a2a1c1ef03ce2332114c54306ee0de432885d701060d3c3228229145a0c5444742298ca2175c04183710c8a08a41a7852d0cce1af443588d30b82235a35ec1e707561abc7d58b448ccf29cc18a88948ca3020c1a6834f0c8a0dc42eb822910121ffc42687e70a5a1704429464586ee08a41bc85d706e2020c1a6852d1e2219144008a35112239a47e046458c8a19445ff8d4310da23647e089b30e1645e4389465199a2213a322c80b165a225a2ebc3790bae020c1a7889f15760dc45228ac713ca08a42968abf0b72322c55582f90b9216e42f08e511f0a1a9426184731f5d175e7888f7f13cd170627b85b91c02178435786a50c8a329a2b9c87722e9143e5c88ae717162e642878b688a4332ac8a741e9902e07a444f44fb85aa36c460883fd1ae513662dc8ffe877f01340228446859f079c435422981060d3c299808304ce0de411442c18a4644cc22180db22e5094e27f8ed48453020c12a825f069e0d34160837119d2123c78e849506320ddc2d585af079608a4341825300062fdc346852084a73b542b9857104fe18947654229891e11ec23c85af0b560ddc8c3849506e20f6c1148253005208841418dc1017e411a114c39f1daa3b242a98029044209ac1148a3b126a20dc5e58b57153e057441142c1863e020a129c377077d08a62e085db0e161a7425488390fea13ec40241b38856445a041c1b304520ddc1bc82531c8a019c0348083051f111c3f9913281070dc404182290a622bac1cf83dd0d8608a41ee8377010614c426c837115d61bcc1cf8b8484a7020c0d9853109b2175c1b8837906ee08a4575839f04a60b0435e828f0b2e40ac8998d0d0772161c1f182cf046e2642147c229010606cc39c853109b2175c1b8839f06f20ddc57582530d7a0a3c12e82e305d60c8c899830108ea3d5c27542c186ee0dc43798bcd051e0f3411b831b0c910a3e18e90e684a713641b8837906ee020c0d982290a622bac152814d073e0c3c1ee86510efe000c5bd8a8d18f6308476886170c42) (ReplayFast.packedGroup 6 0x2a4056912683d3008418e802105fe16c42d685b3006a0ddc282831b0b32152c17e85750c49008601a8dd103d2251c01041e980420ddc016827302060b6408e81290a421734751820303d224d43be88bd0a862b6a139c02108ee315401a8323181e3c62010c0350042374401682a5168a1c7c35b8f2519723f0a010c9db006a047409482730ba6206c601801f1636095c0108f7484e700d46e889db023a04a40168103062a32ac1bb85330ac64254139854893b700d44ed8dd119d1276e01a837710121834429cdd10a6520a640e88531a7a20a2215c42b10991276702849d04b523f67b490c30e9e1e2461b87788a7f276451688fd143614fc51b499193fe2c744938fe514ad25662dc8a5e913b37847a6489784963c0c44e45438a862e9242cc8bd108b079c0408c4302b22ed223ed07709922fc423e8f37097646140d548238b524252084c10914f205440408cd48fcf079c45e47d190d6236c46b8ffb11a51df63f3881d0fb644ec42241e9840607a224dc8d3157628b45b48e1f14e500d618f803488572c3c24d8b76865b133c1ce42e98c3629520adcb9d0d1a2e520aac9590d1a254a01ac377069a0d3c6748379069a0d3c89b8371006a0d04114815509923c6421582e882ab0c641b88035005a0d3c196834d106e0d04114826704c620240aa90e10efa431427784cf0b2e056c2b680211f2e1f4240bcdc11c5617d23bec1e5153e309c1e5877c901316ac247469b91a6079c34d477d93b61a6e5b488d314e61a6c5164743873a17a2328c1d50bed17ee40488590fce1ffc40b877d10ad170678e829a806b0ddc01a41e983d2243a167cf4b059e38122a0cf730dfa4322282c27f1be602ec05f85770a0913ee7a584fb0939141612085fa89f7150c3d4449d8bc2381435a809f12060e0447e43158e9e1d0c3c487790f2e387c3df41e9913e2a140f48ba482a3243c48187e711fa21ac70f8942806b09541a6834f068200b41b88379063e00d405280af1ed2430c3a787890ef2080461b403586e20d04114834d069e054418a8034865b0d3c2994035802a004c2a08035065a17cc2fa90a51be61532196cd4105dd00d600a85a9006a0bbc61f854b02fe17e2177c015002615dc2ba827f084a153a0a8c371068208a41a6834f05de054430683158ca233a20a8c31f02a23c741a0834d069e1ce414d415185de0dc41a0822902a217cc2fa81e3073a02fc16481918a961534282842482a30d0411482ef069a05440aac32d204d05461a082290aea15dc2a9837106f20bbc0c7809d063e0c64133825504c6097c1a6834f005a3c7c0a88155073a06442da90410a9d06460808caa82ab2a7c0aa85c0831f063c0ed81dd0bed05461a082290aee154c1a78371005a0c7c1bc826704aa098c1a6826b04fe008c0c8849d06fe0e740ea8151121e254c3f3831510d5054654f815116ad05fe6f982c9073a009c0bf42ef8b560c7c1a7848f05dd05561678bb7188a2d5c0aa84fb0f5320241c087fe893b17040f287a9093a243c167c2cf0fcd12760a8849c8f53237412d8c3a893b1274542415185aa289c0a886f9101231d43ff45c18b82243c48188fd10d61a6c4a145c18b822bc44118a848b8312744118b56893b227c4f28a451556020424e402d86ee00b2276cecf0be505465e38ca117e605446604045888e011404b8441015a39c21d0c3a109d512862768d24893b05f462042ef869a33a201ac5ef214a1522016c02d0a5a0dc4016849d05de00d42e084a106f2225c633812502ea128c3d44897992a1d5444b88030509225e64a8755112d23664c89156912f0bec2e98819048622441288f12912304a408e88908943127417780350bb234942798897094207ec0ff8343012e0a3a44bc37918e20cf2401c2eb20b11cee04b86ef81ba416224ec035093a1bbc177873b1d72200c11882371b66225a401c035093a1bbc1778eb9100616ac44bc48d07961a3477d4803806a12742e08f13023a1bbc17d88031dcd1bbe1a18125091e11e43774803806a090c2e082fb1e261cec40146ef87c21252250c5d92032428c79284a1202643f467884eb070a156c13684c30ddd20662e98c031bee2b0224ed16d093a2b248818af88c930d641378a068847142468842ef86e20bbc3248423046e08c444b80350b82206446c811d13d123664e588d893d3108c118823707a22062177c371084608c411b8819005a1dfc19082ee90331924807479584a23e342b3879511b220645fe4795827e0c1c83190668c93192444b8035084600b42e08371046e08c412883210f2920661ac88188f2b0de44a488d9027e0c1c83383350b521e540ed8f35129a152a324c423046e08c4324812507a11dfe1f09065202a2c8a324c8970c92154c3bf47c586f208dc11887f304de281c81189b28eff17642db8e010e56397c69290171f950f9674883e5205a2c8a324c0350b82108c11b82510c9235f42a585a9060d19262118371112e088c2db826b22da3acc72f8719194e378c72a85a3203e1f12211c9e9084600d417d85c106f20dc47898897005a1924094811d1396287446c8cab048608843bf8e150b2a09a47228442939b0bec1bc833b1cea273250ecf13023a04a465582fb06f20dc423b8c5520da090c110827b143927a601a85c11e26192408e8129112e108c4e58cab05f627a401382431582))))) (q (q (q (ReplayFast.packedGroup 6 0x20e12780c5175a2e8c1fe8baa80430dc40104035810611dc65e812518aa04747eb8a1c804300d401080831f4a00b404d814716f60a940f48089044606ca044c1e90136022408b8103005a051c01a8021010604dc5bd83dd06ee0d0c04e814d05f60bf41218247042e192417f8339168a3bc40b18641078e0a2414685b5058e1e842398c9285ff091c12185330b5615fc8378029083a161c73e42fd806a008404181370136051c2998089139a16ac2bf906f05fa0cd47788641028212f4134845d1d110bf650382d105870b0c2cb41e98136022408b802d006a00840418377026e051c1a182fd044608c40f489eb0ace3d4c3dc89ec85fb026c0448117006a00840418137028e0d0c17d84210a65022601680350042020c09b809b028e0a945bd8f13044607a404481b3913a2d12044c0831e2608c41a182fb0fe626cc1378e8d027e02242d4906120d20c1a044c0830fe63c4c1a189b3027e094404187c5066a159c044854a828f450c09b409b99d204dc670813708ee008404d81b30925003617d8f13046208dc0064137806a00840418fa5026d04b6874812c826f00b409b8021028d0b661e582e8828f0b64174814685b3051c1e98ada858f2e7c561838514f50b161d09136828f051c2874137858a0c841bb82c5026e0b1c00a803f19320f7461342c7806a00840418345006a00840418377026e0f74162802d0f7214cc3798ce9022e32ac16c82c70052323c6be841f1a4a0bf412b8f7485fb1c9c27542d98106090c17d802d0f7233a408b8cab044209ec16c864104ca01a419a909d1e8a416c25042d98106090c013802d0f7233a408b8cab04d216542a490a509d63492162c02d004200d404182fb1e2608dc16281370f7233a416c85af0b5232ac09f830720d63a3216cc2d9006a00840418f1304620bec1bb8c8f05fa298c21285651f190bf601a802101060ddc789823105b200b409b82fb046e0b141f2822319d21bcc130817306662dec5e68de3028d0b6609b80350042020c17d8f13046e0b14111802d03d10b162e7825106760cdc04481df074602fc1688d7d191215320f4c2a51c021814681872b0dc219747998b1683333c4c118823707a1050e2dc8e3e826f00d4010808305f6026c08e81250252272c6558137158216d41218eee826f00d4010808306ee04dc04d8129024a04744e58cab0b56050c1de848c828f29d45cc41438d06123209bc021013604a401a8083024a04744e58cab01060bec1bb81371582173c29941378486091c574409b806a020c1bb8f13046208dc0cc877f0589008601a8dd106ee008404d81251a4a04dc04d82d9028e00840928035005a07a417d8399031605440a141e9820631c45bd8a9f168a2bfc32f84890d8a1b043708e5515de44b40ec4137805a051c010809b024a07a41528a9f026e2d342a0855516a507a60a38021006a00b40f482fb0732062c0a8895683d3051c010809b024a00b439c82fc828f0ddc0a3417f8ac613b47064147828e05fc010809b024a3c2a0bfc021013604940168117024205fc17d85d303d2247a0ecca7711ae2dac88f8a3282ff008404d8121024a045c01a85330c1a158c2d485491afa05fc69285f921e63b142668d011d06165a04dc021006a00b40ec809b1e260bfc8a18dd104460c0217fc02103b2026c17d85d3068600d4789823105fe088c0168dd106032dec4ac8b448287174c84d90c51d12050c06042ff806a0ddc016835102a2003204dc0351ba2026a062cabb172229cc516878b12a5026e010809b22860314692424f8aa22e42062c0350042026c2998c5b018a0c8c83b8f8d03fe07dc784409b862a14c41278d25005a0ddc0ec83150a62093c5a28a9f02a200841ee809b04463dec36d8e550dce2bbc29f8b53126a3f94532409b806a0ddc19185b30b5a16c417f8301218a225c21483f1079200a40338051013609a218ac1d9006a0ddc016824f1ba20bf61528a9f16ae2bfc3e887191caa1b9c577853f05fa0f5c6988a77223e2daa17ecb9114e63f944a9424f83b20ddc010802d06a205443aa41d9806a0ddc0ec85d300421e9c789823106860bec016834b049e23340f4c7a10f961e6c69e87c683b300d46e8853302130ddc75289e70645008601a8dd103b20a6c0f48109004211dc672811d0252454c0139015091907a601a8dd1021217040ecc109004211f2084c0351ba2042489b41518f9a1d3c3c4875f0f361e0c3df41098212051e01a8dd0825b04b4211410999d2008401a802d1ba207a41bb88370212051c17d85d310320e6484d90c521c21c8412182fb04ae0b640168151018208043a2874f0ebe21143cd4151814a41b43928f74828f0424081802d006a37440108377106e2a7c0a8849b1d520f4c0a382231e9a1b8c32b88bd03ce248a0a3c109063a00b40848103006a37440f48377106e054454f82d902520bf487083f91ba2051c0ec8c2685fb37442d581470a4a01ac27782eb05df17bc2cb414782063aa474e885910ce1234341824b04d20bac1424109806a008408482fb1e26094440c4109821200d46e88495006a0984016883720ca051c5e441e9806a214a084c03504890086010831d03d2008401a8109018a374414d410980420bfc17d85ad006a0ddc28281e90b6200b42a582ef013a37445a2882915fe042445e41e980420bfc2b881e884e7) (q (ReplayFast.packedGroup 6 0x1fb439084f51e26088c6538b44801300241bc837700023c740008477001a174401a913f197a0474094812701363fc482b8876806b0004361800c800300840068035000208a417d85d5049221e485f814106b20e8c2bd80bf05a2411a000c009006a00041a1837905f60ddc010800d005a0494789823110da3b2464a815080030004004c09d1a4900061bc8021006a04941bb800d013a0b94016800100ee01d405280b121861d3c3cb8f6f001100060108035013a0494016800d05ca02cc3d28b571b4e0002059c035024a0084523809d06ee00342e883230b6a08dc1b68273031e05bc08090651c82457426b4035813a0084006803504520bec2ea824910f20cdc773835901de05d414d4035805a0274010800d0ba202cc01a82fb049221e46018ac101de10ac27a8d131e2502ce0068021006a0bec1248c03003a04740ba4035813a00341728379005a00d404ec021001a027417d85d504920cdc05980dd018a0d0c18380f9139a0d64118826f1b8503e662d8c6e81bb02cc006809d0baa0bec0108249066e21e40ef80c506860c1c06e89cd06b20e8c7eb836d05a20f0c29440dd801a03e429680dc81f3003404e824900420bec43c85d5066e03148768399005a1e5c08440dd813a00841bb800d0baa0bec1248879066e02cc062830701ba03e4876839906f2064c0168109014a1d3c3af87890f9a1efc3e78ee102fa09b416a8cfa821333b476b40dd89fe15bc1978e3907821202062c0b3001a02742ea82fb0042092419b887903be00b456087211e26088c5a284f5054a393a059c021013a0bec006824910f2175419b81df06f23bc405991430c3a1c8485a40b3813a008401680b30eaa04943e38495096a3c4a059c02d013a0de400685d505f60084124833710f2077c1bb8ac11dce1c842d7850309fe43fc00e80111e26124c7d482230796148c16085d504920cdc43c839921da14b476b844301ba248428d80b31bc62aea059cde302aa056c4698b911a1e213204ec379001a08a41bb802d013a31c415284330bc21a94059890f113e27945228aab22ee2b0a059c2a508661784352871f0d6e03144c88a651f46282c46d911f16d90276006822906ee10cc2968021005a02743aa81e90ebe1e243cb87c70f9e1f341118c5080130bb4004409d801a08a42e88377148600b42968b450b722a7c2f086a5026e093a04dc00d06da17443c885b5046241ca041c56f18c2217c74d8275065900861bc8319001a14b4016834100420d3401acb4506ee2d5c2dc809a80430034296825f068208a4638802d06820ddc1a68147068208a400685d1031e00841bb8433102e0d34724802d0f7200d424a848d022a16bc6944035801a0f6c01a811d0af900d6247824d1a5236ca010c02d001a0d041a6822906ee43b42e885d70042132479b911b21c500862fd8a9f16ae1a6c2dc8136801b00847d2800c804300341a78dd1045100361b883790212020c01a8533001a34941bb8021013a04840594109810600d40108533001a08a41bb83411e2608dc059c8030e760a3a041c0830642020c01a80210a660034114837705f60d0405981170242108420c40b3806a020c1bb80211a4a02763568a40810700d40108533001a08a41a083771e2608c411b879519d100d60418321004219ec0068229010600d41a08251004208c44e0850905f620245604083806a003411483770a66008417d83411e26047409481090b52020c04e80b3048e04b482b8cbd20d904b673e902b0b0e44cc05e8e08816709a4175896b22664054223409d84862362041c12502520fe409a4035801a08a41a08083024a00d41624083801a08a41a08198801b0ddc00640458ac632943b9400d801a027404182fb0ba6008429980b30212011482b8ed9064204b408b812103462524744802904862442096c5d3077e3f3a022c09d0a66020c2e9800d004202cc08482fb01f204b408b8121064201120d1c5d3190901162e982fb12923afc022802914c64392022c243008a0882084c2fb0042049408e8ee704862242059c2fb0ba6158c706839b13c2087c73e872106750036041809d1e2608dc29985d305f627840068ebf21c232a2006c5d3005a1ee4006408381060424692408383b2049478e809d0a66076409281a30042020c03a80b31f61020e01681d90042027429981250346160c1e589c107de1e9419190491f1a15ac7d88e4505d2020a0d1c02113c20f32084c1d9004214cc04e8c71192a1d5408484eb063a133c2668e890b2e158c2f78e3b21c9042608481a30882111c7228245004a00544908474848b377421684ef017e15ac65f41a3992a1d540d180250772110c7228e5908e9068e1f190d5046e377421681a306450766144829b005a14cc5a2802103b23c0416c8f2e83b3091474e8289004202740168b450b72080c54f8a650bc2076435283cb163e2fd43ed87ff223e20fa0ecc5b90c0a178437086a51f860762122c289040602740168245091e08c42d58a47112e23f2144c53318e2008419e82850ac6096e1758596849f237453e825b147243dc5b741e9824a091204ec377013906ce40b8ee902fd027604e834d06820084016829b028e2f0c2b18c711f7d051e1528b57153e04de24e82cf0fce1ea204ec021069a14cc18f8f1d226e1af419e409b926a13ec54f402186f20082044d0850b01) (ReplayFast.packedGroup 6 0x188c314863b0d56044c2038c0507f6125c6a68dd504ca40746a383c38b1635521e0cddf01310efe1b98ef083e3034c0f843bd980a101c6a842a79cda353c6ef8fdc848b262c122405780ae07266a5812f8802354202bc057013304bc6a64057809a36ac6a8812f1a9a07246678057077210042038d4b180a122c1308265203a0b642928d2d1a8e355408f8d0b01ae113415a858b09ce06fc2868c69013210bc21f860900e6353a0e4cd51077210042038d4b180a122c0b282d8825f0fec6a8403f807e354207ac12f025603d4246403f829a0ee41de803f1a1608040e4814d007a00fc68581d3054d0ef60e4803f036e342a153cc09180907260e48d4b029a0ee4076803f1a163014604815f02c632b20e4cc69019605341dc843507ea100c6a68c0504c201ac1328d2d002a351c14881c9054e189c6aa8607056a330a01fc03f02ba32b201fc14d02c2301401f806b07733544056840107f6352c7558d4c876f17347f58ecf0be9081e18f8206873710448b08fb0865b0e14196424194ca2bfc72b89a4819b3d140668240872b1794708438d86fe17dc2fa84c30aa638441d3859086f30ce42f0436d831227b21b5c5c9071a238a1a7c5bd0c26168c45f4319869e0c621afc88f021a27fa1acc01319ad0d461a883ff07f62fea1a8cd2b080e2fe21a7c40707fe36721a6c4ab09a909ce13988ec859b0d244a74093859a024a1a2c9e3080e0fec600434387f62f3c0a98be286830fec5f5433ba1da426c84080c086731ad434886a515790cde24c88bc866b0c2c1b743338a2a115c38a428380b601cc227862e84ff0ac47f3419b86ea0a0a023cc1b183e12b45f44041808214c4197804f0096125469240418a62084419780110082012c023833303720da412f827f0176382c467819a866707ec197804b009e14c424a8ce8865f0844000823882a3168c0a88f78865b16f42ab83311c021c643958e550bda12b45084323844e0c8a186c30d07d50cae2de8c72864700044b64321815602a41ce431f83aa075c625431d98920c740a9815d17a90c766248bc117890c6e855882c8633308c1fd8c24862b057c203815919210c1e75d916107e10c165e5815f02a62f7a180c01122b10bfe24f891885fb0fc41f780ad17610516158814485f7071c89b42f99d763d542f942e98a8e0aaa172c90b1e4225120a2c0051fcd03ee0a280fb02c6123a107c059041d0b6603580ed2299090e2dc8242856f16f481d420f841e0adc33a408981123faa167c3ed19ea0fb462c8c9c858f08d415540f9a1363cec07c42c59d763cac1f783c109750b06795900508810a9627e86cc853704ac78e428f89fa184a146c1e711690a2611c90a7072909e62ac8b9284e7249c086886a84df023c0724251a19a0eda127c7ed1bee0512117c305045d09361138c50848f33cc7e14245936a304c4ca42378ba608da117c22f20bd090e3468de31a6226841138954834f174c1c98cf682471104223840900fa371c78381a680a3019c0284093817e0b441f5852880a3024c09183db00a108de1c9873c836716ac2d781b2826f010c1f14091827e0dec09b85d9000208dc1aa8229027e024427981b703fa110c0358ddf1fa504de11b8001026d08de1148ead027d08c6400854884530004114837b027d08a606284a3137224b210fc47709a241e2109c2590a9609f401441b3836642520adc02d1f7904fe0008f7f027e26e4109815b043e0dcc7fb89b902de23ca10fc00310ba319443a888a82b7056c109813f0452000c0b78dbf021a22044f9817d1e1e3bf410f8d2682b7084c0ad800308363d8432242299b7e051c081848707961254442421f84d63172109cfab0e1637120ecc04b1cba04aa0bbc2f313ad02de0ad8ad70002056c0bb8213152e267405b8f11166a22dc5a381ed1c1e174c1d7837f1ec63c3c36986f910661a6431c8b4282ef07641098f1102b616dc5a38b410e323c3c373859d02ed07660ad8213116e3c445a387ab133a36fc0ec810719da20ba109c15b022d03be2d780ee83d33dcc3698ef483bf255c05581d9a136174c01685f3000e13348a541a387ae12220adc00102b5064e2e9856f0492094a0adc15b032605bc4c041938002056c0c941998ba6114a0c9c147032626046df810d1591064e4378e531145062e2e9909b1c7905de2cf85d30b6e137c0c587a3081636ec6e441758fde2b620b7c35f028d056e1e9814681073194041415184d6407a0a3c5b71fb21674675414189ee156428c413f9a423c3a09bd00d19e226e47c54135891e15842469065025504b62d783c4825311e44104127a1e63ed2092c5b91c69048601b8670823b065432941179f2a3c3a08ac40b134104462b78e9a821340548b141019f0e3bfc2a9909281f3174c1818393000e459c2f4813f0596044207bc4a9107103be1b5854881bb45d478e8f2f07723392062c4a31335029e0bb80a702e502ce10580050031027641f840b1039026e13c88231ea100d61098ee2805b15dc2ba80c08043171417c832a801b05f445c4009941e172c5a6400186e20034297800d00420274000800904520bec2ea824910f20cdc0ef8359074602fc168802d208e15ea016c2fb10f2175419b81df028a03dc23f8a6c80130024016809d000234940068477197a15ea016c02100120bec006824910f2174419b81df005a))) (q (q (ReplayFast.packedGroup 6 0x2fc44338017040631dc1cd81e51d5600d41d082850b9a038c15586830b3500d61bd80b706e60ddc8988a65006a26bc61e883e806b05f40b4816f006a041c08a898482df2fb468483fd1a0905a66fd89a4828f37441d040fb839a080a07cc37b10ce2fc477b81d709d6080a00bc3df002e038c631407b83a605a407d400d800600340a3816f1e222d545a3868d1e2a0f2c111849516e2040c6df89a6801b05bc12e8003001a3ab421380b6801b05bc12e800d00ea01ec75687af016e111425387aa801b097400184eb098631c40b785b71e1e1c0c2cf85c305a61b3c25890b901f22984756800c828f000412e816f000608e40a3821f0f563c3c85c8832843f087c3b38f0f217245a210fd09b1e1e3c543468dbf0b86088c243821f0f3e2be41a390ed0676092416f9128828f2d0457d89a11ca6051a11cc2391e22269c5a38b011ca61a3212ec96104ba040c0008dbf01890976251825c84e33fcc346425d892a2cdc1e5868d166905be0b78eb884733c445aa416f847200040b789a08473403c000868d079612540818dbf09521faa0b7c16f201d087e4c389b9123108666f48a5c842f133c328907c83e33c2406082c30be9073606f828483931a4418841af82161b7a0cec001131d0076011801d205e0c02039cf1d08ee01cc4414101820218120a8c00106a903d607a8494811f1f7c047837302a23e941cf415186e60dec6e8834906420a12047c7df011e37441b9852f038e1fc441c880d02a204be0978cc482a316f43fd87ad030d023e3ef83730692023c3f8826706f614bc1838bcd07961fc42de868d0bc2380430d91390d4a1cac403881310aa0544428408f86f631c46ff826304be435c0478284832f097c1a24189a19a06920c3ce010e561abc38f8697071221ec1d582d702e1061635f8516830307040f8417185e23a04576888d1bda11640e18fc682ab287c5bf8389155d040630786bb0dc23e7c1e984f5020104be27b85590e561cb439786dd0dae183c7e18bbf07ea1632084ce0d1c363d9a074c5cb0ab20e2455640d586920bea04ec747044e0b5414c85bd042a0c5c0ce8fcc81333c3430d4097a0960692045c5e10d6a42bc1d74073835e42a2035c469087a3e6c896405791da249c13986de80a7043436f4035813a215a014ce7f0b2d00561af896c80130dd4004837106e600d420d8029065e00544678072806b00241b88373002a015c02984131b46328c296853104c21ec404584c9012e00d4035832f119e349204bc309214e309a045c37300120dc404583090f6a429c223408b86e600241b8801500ae014c6d1825d0a5a328c2098035012e01aa029c05706e600241b880150a5a01cc72380530bde3e32039c9b70881015e1b983710036275425d85ab06ca17dc29680528013015c0148008807336841b7402988361fcc68a90cf0a9a0db40c38cc91299002602b80090052000c01c402986ea0dc4181807311f20e4c2e98eed181a23ac00390e5096e0624784844308820f6404580290536086474240738a5a0dcc1ba805388861bbc89940398a5a00241b984430882012401c86ef1c9900e600484430882012464a853100720f8c18080270212132469240398a5a0024220900511f2110c02483cb192a0dcc29883710072061423b821f07b243ac722892109823a24185818906ca165c14d80290bde08647428f390e0a0d1418c8c0b06a20e9c0aa8bdb064e0c8c516400980ae0dc403d8413082e006c25c806b0012004c18488d5066a014c0f1877280d7006c03d85ad06de078c744852d00a6165a004c52d1e460dc400d8ca3082e104c03d84090b6a0c0c185800907b63cba004c0030a62002475384c30a4e13242658e890b2e154c03583ad0dda1cbc2f38b5a80d72b7c5cf405780ae106c20b806b19460d9c29680730b6a0874284407386e6015c20d841300d6328c1b180730a5a0bbc04bc41308363a2c2cb40738a6214b410b807905023a24131821d09a60784635406b86e2006a02bc369098211dc2d5836721c901561c68f4a802b009c00a8238807f053451e4031877a02640e480311a160ee4021806b02ce333c02b8cad01ce0f046a78d51089201cc01f901d04c209946aa8d2d1a8e0ad406b858b0c0209c40e681cb1a8a354c6a484611f39014e23285f1207d00c604c803118d204bc6a58053085e01247164053825e352c0748d5109ca130c0f2805300aa016c6028d4d09e2099480e8d471aaa162c3e0852d2009014e0748d5109ca03541e08d4f08a2070c0398057195a00fc0b8862f0cb6190c0ca819719f2025c0298cce812f0ee40188c69025e352c02483bf012d05c60188c69025e352c0748d5109ca03541e08d4f08a2070c01f8099203a355415a82bb1a8e35140c081710b120654238866303e5014e02b8cad01ce03a401f805283030ab40188c6907720aec6a2829f05d9044e089864d030103a66a98d5108020fec6a58eb71a99032e16e862b0d0102867a384d480cb12ac216403180ae32b40ce83bd04c201946968057195a0f140748cf900ee039c66781c91aa2032c018803f077209940768d4702ce0a447338d0b0c4e139c5f7871d0c0e02840e18d4905b6354c6ec83c280cb301402b8cad1aa2032c018803f00ca185c31082a6878b35441e283fb1bbe35321e2c1c91aa2032c02b8cad006200fc6a78431010a) (ReplayFast.packedGroup 6 0x9142e98a0f05e217447a48b4c85b3174c4fa427b84f635f2161d0b709190ace2fb84650be902d605a832a841308242f54171994617ca01acb3f006a05c41598b4c85770e547b941719f4a00d601a813f169a22e40b88b4f0002267c50482f1117e041c8848830806b0dec01a42739d022bb422c838905e21ad4348861107520eac7d68ded01a6070c1394171953228241c48001133e16e489a8fab17763814308872b01a605c201ac03512623d7459f42ad806a0ab45a642b584520ace85080b6855b16f41178f9314110aa638d80b6845f320c05b418191ea23bc47240a383820acc0c086610145061e1248ad9228d03de6e580b7816e00340c980f71066176a07bc0f70bb6003405b80010b86064c4cf40f7801a03dc0c980b681ef176c2e185a10b3a22fc081912f0a160f2c243849515f102de7318e5f0002398c4d38187126e1ef400680f706f602dc117902e830f398c4dc8b4680db01b40c3417180da05c2065c06d01950a9e03690c6854701b4199429f80da196a14dc06d0c650a5e036862a824301b4090428780da112a140c06d1c4909ce0368fc680c701b4031425d80da17f2051c06d0145002e036800a84a701b42ff4251899a033211ecb4516ae24d404e8227117a327c1ba8a64847331845a642359616345a10fc9051355086e1138f76839b076c0ee8c4a823b178c298807281d32ca4039c0e9166601cc581849f221220f2074ca9300e607345998001221203a42dc871f1bf226241bd83731156294408e8de8839b2a4c10d83d500e603a4000819f035e087c08e81cc843f0f5436f421b966644240008219893e1faa074cb33000203a410c88e705aa2ccc00083d51fbe3f0c0d54219966603a449583d51f8a2cca074c001131203a448d41d38a5e2d7a039cb33221201cc41541cd86f61f5a074c2d51dd62b14357845480e701cc07441ab8a5e26aa039cb331ba20d240a68b3300e6461c29790ad080e0ffc0ac8ce680e70d241338b2f04aa2ccc0a6852f0b9a39248568b2b14062a4c0398bd917c6073428a83f70df501ce0ab815318a61a3c34586e10d5e3f0c1d583cb064e01ca0cfd1091665065e4d6894113722d9a0b7c7a31e1d051e1b98a6a81d300044cc408191ba236c2ab88e080e314b45a6406f930a21f404088ec80db01b4037870b028e176c2e187ad00e2064c036806f0e1603a20a3c06f0e1601b473b877481d3398c3dd4071801a01b2037c60b00db1e3410c807100da00043a8406d80e2086403681ab0eb901b6038814704321edc037806d01d21cd40f38107033e19546fc8d331f4a1d4a074c07104321edc1a58753221214bc3b087ad071204bc3ad40718f6e03a40b7819700e2074c7d2873683a71edc074816f032e01c410d873e80e301b403882950cfe1c041a591090a5e1eb451385590ef6086c3e4419783a6065c10dc06d00e235d20e9c1d30a621dda0e9c53106961d020b7c0e9028e1edc036807103ce041c0b78297032d03a600081470f6e03a4298821b0ed6079c0b740e98002051c3db876301d21fac0f3816f03a503a600091090a5e14c43b887ad01d21daa10dc34b0fd50866037807106ee086477e8764828f051c3a4421986e61e020d5c5310f6d051e0d5814682df01b4038816e83570dec00081ab0ec9074e298876a83571d5c0d583750f0106ae037806d00e21e7410d86a1044e19f40cb82950f25065e29887c282df0a5433c809e828f00043b6814706ea1e1a0a3c06f00e23bf2062c9b900020312007c00f1141045610c899a81f3229c54281ed15c503ce2a58e030a9d03766b68d79074e346a061c4b70ac23ac4247407b8a22201200ec01d20c901ce603840507fe356201ac001133d005e00b807b0a4a0dec1bb8bf101ba00d44338073063e3bdc2218189184d01ce1bd8203002e0dec07c401786f6080c119807b06f6080c1bb8bf101ba00d400b886706e6080477b80e3018601cc0a340c386e60dec06183a100e701cc2b940c386ee433463885cd084a111c026812b01e6097c174407b86f6080c1bb8bf101ba00d400b848f1e3a12542d585b30bbe045418f8201014a01ec85b83db1b66097c12a912480f70ddc1bd8bf101ba00d4101848f022a0c7c2978201018616ac2ef8017220213ac449807b06e611ec0d585af0a92153c75a82771f4a0c640cb8897181605bc0e68be507fe339a0e6c407225505be10582bd039608f433686690c2a05bc0e6834316a20d020e6cc2d050630ca0b7c3151cf104561bd82031e3a0e8206ec25107d500d61bd8373022a00d406e8202822b005c08a81698ac60b9a08ac017006a361c01a837b040603e61b980dda2ea0e8201ac37b17e2037415180f9006a045412a8fd2822b0dec5f880170a8a0a8c07c829d04d205440b481150a6505a62ea8252822b005c2a28bc281f3037c16c80ed08ee111c82040dd806a037401e82650555037601a804b01f20aaa025c2631fa500d67a7825f1fa5005e00b837b040600d4247847908f60a140528234806b0ddc1bd8017009603d45f8803505520ddc1bd90cd085a110c0d24035802e0aa47a7837b06e6037412f8b9a802f0dec4338bf104060dcc1bb8017006a32f430e84cb1eb23bdc1558f1d050e008c88840fb84ca098c7ba4035806a03e41bd886704060dcc1bb828501ea038c0099118806b0dec07d80f906e6)) (q (ReplayFast.packedGroup 6 0x10601080731662170c2ed87130d6a000c014800d16660dec4dc88f70172174c084402180520034598837b00020084296893d137226aa010c003005200340398b3316620dec00089a9154a285449d8b65016e1a64385871306fe0e4c345869d0d6a0ea46ae8a68800700840018029001a2cc41bd80010a5a087c7b289aa800700a40398b33001a2cc4192800306ea158c1bd85130de6008404882290c1a3ab42d48151212a09ac6d68041006218dc062869f01ee01746d783d3149103de014837b0002346448440c591962cc2010c02900e62ccc598811106ea17141bd8483000206544d48aa5127629a41798f650702008470e82250e1e41ec0a780e7022502e649f8b31000602dc38586dd12763e841e584f90d161c24014811101720dd447f85a705a60312006c0f7001a2cc207bcb31000203dc031819681ef2cc47888b291662000459980f712f2018c47382fb05aa0b4c2c985db08d61c444c185d3012103de5988b29137200a4599837b06ea2cc443a893d056a064c2eb40e986ea23fa039cf11166101c60a181c92269018e1bd802880bf154c2ac8238805303dc5988071033e01cc038834b0052018c50c888900be2854297809d142e23dc1778373139d018e0a0807100be00a403982f100c603a4463908b1606051c1c486890d1636e43578aed1e0e0eaa0a3cc53020643c424740e980e6018c16f805e80c7067c038405f800201c407b89af069625a401481d300e500a607b80010a6226bc07b814100e214c42968b4d00be0d1c5b487bf22d6440c56e84eb058208cc7e982650051017e2de80f70a6201cc0748b331436017c289806280bf01cc0748b3301ee2da450d805f169903a603880f72212286c296814101ee01c48848b69169a13dc10d894301d223a456e40e98b9613dc17880f711923e7c09286e508e61a448478c5311a22c12039c00112f203dc0748aaa80e301c441d807100e620f407b8531106d01ce00080710fd6203c0a387f701ee20dc08e8072828f01c407b8fa5106d01ce16f8b3280e301cc0f4822f020e12a40388e4b028d01c603984a916d207a455581e7045e041c4a18227062e1a3c34586e10d5e027c5b78f3300e108be0008073095226ba0f4c07309522322039c8b3045e07a47d28531165201cc1b08a02845f07a4074c52f154e1e3c2de85311f4a2aa40748aa513be3f8c14341e99f4a14c4000896912f2074e4d6852f135226ac26c807282df017c031414182de14c40a0416f83a62c9a07bc0f702dd031659480c51255074e00081d3094626ba0e9cb31045e05be7bf813f142905065978a93000226640a0816f1166074c0f48b3309462cc42528dd106a620ea0f4c1ed0b7a317c52d41d383da16f40e980731c0a11bc15d41d383da16f40e982df18be273c07b8a6a83a707b4599846f094629ac7b581d30ba6286a0e9c1ed1d0e3eac0f48e0482df05040008aa31336230452e8b5d03a605bc5b141d396c201cc17781d2828309ec5ae827b059a05045b08aa30002266c16f807284f709ec0a082cd00020c844bc81ed06123eac4d443098d5e1b4c18483aa86432a4c2de81ed1c2e3864184c37f07122ccc5978c4b08de3e420a0c27b028200044b489df142628642de8308859b09ec0a082cd14323dfc5b742cd859a2aac7bf89de86133b041b988f6859b0b3450984a314350b367bf8b63059a11bc1b986b31df2250a166cb6303da0dcc04f894284f70504444827b1efe232213dc141118e09ec03988c284f70004439888905be226a0a0c0f704f62ccc59781411192226c184837310ca0b344628559158a230a188c3031be10c261bf8001028221cc2de889b165e0dcc7a5886482832cbc184814106e624220a0cb2f02820c241b9893882830c4407b827b165e0c240f685bd16660dcc4a1893b0b9e3eac70286e906fe0d24166873d127a08ec2e3814086230004597830906e6239a184c0010612266c4bc8ec10b7226a2184c5bd1eba2a947608b5c84f72cbc07b827b16c604745ae427b81ee0c240008311064207b413d846f0726047462584c309d21b6435a809f06e624ea190c8c9023a230a188c46f07261abc36986f906e60c440f688c910ca37fc16a85530b210c46237809f09d2384c4a143099556047455242fb91ce03144d4427ba22638020add02f0a0e008c00990f319da056c016827b018109e62438e4a83c7078c1d240eb81d6156c2aa8b9684e72e1c5388b8881d709e45c740639c021784395827280bf16e42f086911c021cac34a85c709ee017c7408c5307123c5c702887b01d6157c2ae814f00c50a1e2ac85c70e3e38847d58f7315be1b5c37c81cf1016163c15e828685df25c419c873285db377c3ac84ff22190b7e2de8fff00d9044607b89f505be0dec08882ed0d45044678780f7000616dc2e28c3122f623d47e8811085db0b6407b90c50006329410b42e9a13631c4022908685bf03dc09f8116842f158c2cb821705d607c216ecc5d06c6044216cc2df05ba0b6216fc2dd0b9a09146388ffd0ba22d342e985bf141e18fc5a242dd8b9a16fc2ed870d0002333438f42d98b9a00044d242458b9a0b6416e89350002174c5078ccd048a2a1c57a837314ca0e047039130848b173416c8b450ba22d3430d85cd05b22d1400082450ba6283c17885d1169a16fc2428f8485bb173416c8b450002) (ReplayFast.packedGroup 6 0x6842b18045000206cc2cb82e302fe09141be848f023e44da045c00104ea03bc08b808b064503be0008ea7008a0bfc066c0b7051609ec72d8286813714b46d690950b52141c44b408b9f1e25ec0a14045811631c402281b6811700b40458228808b022c01682290ac6026c2d48549082a0114267907d03aa17e204dcca5218a085a045c08b01360b64016832318e2000c0d084f908160c5406685f3098612bc36586b71f3d03360168c710006068420583230aa615a480182ad0de21adc896409b98e2000c01683230002026c2a9856d0ad215ac2b182ad034213dc27984eb098617c42f786cd019a11cc15d915b0ac2049c0fa812a813713ac01684cf099a165c15d8e88811710bc04d8563085e31c407782d9001a218412d808a81df158c2178c7101de00342fa84910c1903be2178c710ac603bc2d482c30a91026e638856301de026c2d482d9212a1524246829d2089026e638809b031605fc8628100836f13ac279905505c206dc19e43458fb20c8a1a1caf5150e381c08840f981f2381411243418d1a068219dc74b00050cd6113832281d307b407443339eba0c8a02ec05d160d031602e80c4864701745a240cd80ba033202fc05d00bd01ce02e807280df0174037423d80ba08f200ac05d0029020602e80808643017441b40f980ba03e202bc05d00ad090602e8240862b01747fe430980ba2c8217fc05d22610bee02e8a8e85df017481c42e980ba1e6a169c05d0edd0b3602e8778858301743a642bb80ba1ee215ac05d0f410aa602e8afe854b01745ab428b80ba283a143c05d14c909ee02e8b3a84eb01744d2427380ba2912128c05d15a508ee02e89ee8473017448b422f80ba2612114c05d15b5089602e8a84843f017457141f180ba1e620f4c05d114d074e02e886a839301744be41ab80ba26520d0c05d16a5067e02e8926832f01744ad419180ba252a0c7c05d121d062602e895e830301743af417b80ba29fa0b7c05d16b5053e02e8b2482930174526414780ba240a0a1c05d13b1050602e8a56827f01743c2412d80ba227a092c05d1129047602e88e0822f017449a411380ba22f2088c05d115d01ae1e9806a81d703ac139410988ee000a080c2750ace0642051c0d3014503de25d800281e7187400140cd891e3c7423985ab019a000a074c717151503460118fa8819b1a642fb85f5169a130c2a982a4818b00044dd4095871a4232047c48b1ab5013e1ee804f060214ea045cc71099e0942016cdd104ce44241a4802d0a5e13ac75d8c26806714bc856402d9ba231c42e6826304be13cc18f80331c8213340168867076e3bdc04590d7002e0f72045c033005a00041be402d89e63744000852f200a1734019831f1c820524266825f04ce0d148258263079631c40fe80cd005a0f7484c8097091e0dec02484730b5e03cc0458687125e023c50589a1122a03dc4aa408f9f4213e436d81810069022e3f587df044e20ba016c4f31ba214bc80285cd006631c418f8e41099a07f4066814904ce097c131837b192a06dc7d881b5088600b4096848f01161a1c17f408b9ba2000412f8267068a095460582630a621fac3ef8bb7188a089c20380d1012a20446d8884a80670dd4279831f1ba20004297900504ce097c13185cd0796219c5f88ef7068a39242758033031201341b990ef2176110c2a3808b0d0e00d430d892e81170004298808e806717342798dd1000214bc802831f1c92097c133834504aa302c5f888671dee07941318531079631c400184c3011610bc1b98033011f1fac047884b044e1f92047c0010fd616f4047822715062042047c08f0fc100ce06280330c6a22dc4438fe310c500ce0838a79034205ec18a8fbb00662f3a062c0350c362672045c4f31ba200042979005063e097c133834504aa302c5f888671dee0794062808b006a2604881899c8117022c01a88a5220622da045c10714f202dc2de808b1c0a0014626864a818b000429785310fd616f41b980e9044e031207bc2f10b960492074c7e10fc6440c3ee40c590222a0c42540b7818a2a7429880b6818b031454a846f152e16e405b84a5101a44242978aa1221600d2062c0b7000225dc54b80e922120d2c29789dd006a3f8c0628373120d03a605b800112ee2a5c297803501d2241c7f18fa513b903a605b8a971f4a02dc1b98a3f0a5e00d440680c50b9a31c4724837b0006063c44c810702fa37ec6e8826717a503165508a67025d02e654b85b907a61a340808a9a816f2a7c02ec5b705520172048cc71000501ce4d281071179018e1ba839e80bb045c114813f1d5a4622010ce6b0516407a006c5630be5000e5498021000226a40008021000604745998531135a00342ac81aa801b008400181ab0006047459985b90b8e003411d891310150036010800d12d2000c29889ad06920474599812f0006173c010837f070a1cf44b9400d8002008400689ad00060474599806311ce0e2473d40298b7a05ba010c0211eba2ca2010c06312760174010893d001a2504014812f070a03a202ec0031666047459440418b7a3df2010c52f000500362988003966216dc001800d05522852006cb31000600a41bd8001001a24244bc89df1dd61c2c05b400d80e62cc401085c3000600a40068b3306f600042ed870b0dba44b402082fb130625a43b4909b1d8e133417485d303e1)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4000802f0006327c66687191caa3d8c35782f3001205bc0108116805f07d401782a900a6044a001c00300ae01c41b9849714b901c605c805780120dcc0018001199a053c177837b0685000e07e8001199a0024001814f0356015c0cf837302820dec07b4057800600040d58323005e28a2001c00104ea4044191802f0012015c00180531cca0474113837b0311000e07e805706ae137c0178001199a16241c280951c023cc438185e1035e1abc72a86c7142205e4001810d020201c2001c48920ba11cc2cf8fd50005025619184df0b1206546f48e650216089c2f0807185e61ad4352903d1cd6284480f80d3037a0abc16d868503e5015e191802f00ae0dd41bd8095028d015e017800100a601c4092822706e6015a07ec001199a1784348832301fa09cc00081c9150e41fc732812d044e0dec0c740fd800207240178373031e02565148322805f00bc04a8a86805f000407e8375012a05040d5837b005e067a080c009023a049402e82f3004101f603e811281fb025407e8001033e0ccc0d540fd80023334004837304ea02540a7814101ef0de408840b9800209d4725800104ea043417f409587aa0c8a047c27b050e044c154816f145e02da03ec10d01d101767328127062d015602e8114802b000413a801500aa3ecc0e84015802a074411482f3117e040c2de83e70d760784236805507961bac20480ef086e0684191861b1ec20ab202ac22905520004666801500aa078423686050d76023c03e81a0811f10dc1eb832280fb0774191405583c202e4000801509be333438186d50c0a183c16c81e100aa01f40888343138a07b431e407d80aa005400681d10002333426f871f1bf241fc19b4055802a0784236800d0002074466687191caa181430782d900fa130c84b81e500aa03dc080405583c200542368001199a0054302860f05b207841bd8055033d01f600a81e108da074400682f3000233342f086b50c0a183c35d82d9117e040c04a8179011e102421c807d037207941c683aa812b07440008ccd002a003438c8e550c0a183c16c809503c103de0bc8094812300041bd80fc810703dc45f401580120a94041801503420744000819106463a9c0c6809108161c6462b86c90aa615541568fa7098612cc0be82fe831b08941bd8001045e0ba404881d103d244d4725817d020e1a94081818d06420d742478957047616cc1a383988323087c00a81a106460f4c3464083802a06840e880010322020c1914191822e003404881a103a209b42de83e71ec63bf415b85e10cfa1bb4357837f0d22050c6de853d03e208942068383052a027c71387068287154c2aa81430be9020e4cd8f8f0321005613d8207002a064c0414015800209d4156820706f602440e8800105e60bfc0be8323016e392c30d8f312116040c08383cb1caa0c841ae8495002a0ad40ef42078002002407e41d183a2044c0fac375050d074600482a503a2045c00680b7013a0c8a0f0c009054907761eb8d3d0dd6432c15641d186e60a1a0dbcee505660d32023c0031c5e011a0d9c3ff1a5506965fd83fb17f1011e02383fd1b1a33f42568d88833302240454197811211020c6c251021a07a20c5c4c3011d06060cb846f032105fe0d2848c82d30744859415999be05640ab8c1d0a4a3472017c02f0645050e2e882ac824f049408681408203392c13c81031c523ca207ec0fd016d01be03784ea81fb08f413a40fb821a044a07ccc791ade0a4469d40f782122342077c109091d034608480f6818b0224047409b89561372001c4bd0005023e25f80028117130400140898836000a037c4c7000501ae0168206808b002404440398776023a00dcbfd0425004666686fc801314c4004800d800209d2004c009064603442968345055900261bd810101160034004801b0072004429880c480730004298822e80230004022801b13360404045800d0012004407d806b0a6201ba00dc0fb0202022c00680090a620c8c00884f7220608e410d823a802314b429882ac801b14c429682ad0646006c0008ea7002200342f880450202022c1cb837f01f6440c07c85971d120bac8ae401b820203ec2968001194a03ba006c01b07960c8c1a080110202022c00685a90071006e00881010116006c2f985a9024e00e61b1909480370004080808b0ac6006c2a9856303420114008837f000600042208ea7064603e41e98722802303ec00080110da2312c07e40118022199c0a140118022040404580fb008a00040a185631c1a026c01c8dff0b5616a4122827d0a920a2422e84d703c209d40788ccb0515050e298812781f6000407ec1a106463c5413a80f18646034611381168023004402285631c1a16a45be401183ba063401280fb0a5a01146ee80fd0bde379c89981dd031a00440788077008a17d406882448203040407d85d30a5a00041be839306063bcc1c8812704aa0d1c127833e824f14b42e98101072608dc1888257058a3f4a080c0fb000206641be40fb82d203ec2e98373011503ee29883230a5a0ab486c80fb0a620c8c08082e70aa639cc62b40fb8a620c8c29682ad0c360f2c29680fb05f2309a07dc531020214b417c864706463c5411180011d4e14b415680fb0556165c1358553051d040629881a081fb06346db80fd1bf903be15681a1064606041698fef0599022e29880ef0116) (ReplayFast.packedGroup 6 0x34740a580d30062337c5f081bf05a20a8c6ca40198062082c02d816702d6337c5f08cb701ce0b4401b825d1b2a19ac00c404380060ffc60e8dd1007a010c192809902ce01c45f040998006010c192844f07fe30741fb82651ade00c41588dd1007a026468e80d30142337c5f08be7074a076c67f40a181a6113c10582b100b602640b281c5196e35ec01b82970142070406580a30c5a199476f80190df60414116404380060ffc60e83f71b0609946b780310562010c6e8803d04fe19bc336851d016635ec05a8d1d09e6034c09e828319be06ec0e18165038a0e8c6c985cf06060d340778ebe816b02640b3816b19be04ec65b40b3876a0ac405080d31a3a059c0b58cdf024232da050ce330cda113c141829b0382337c0b38d1c813f000c1ff8c1d1ba214c413280c918f235bc02d803d175e098469d80f904ae00c4158820b047e00147f3801907d236540d88535013e0b2c1688d611af6083c1c38672813f0c9401882b10b0a3cb45858d931af62f840e781670c620e9c68e403d80062ebc6e8803b013e362c1ff83f7183a360c01e80ed04ca31e4298825704c22b346b780311a7602cc6ca409f8076027c17e8c1c813f00ec04ec405200a360a04cc099013a05647a0409d813a347404c8c1d02c6057c65b409d8132058460e40998006026468e814d02ae057466f8cb71d3a13cc06a409981320c945d7814d1e9e00f412b82651a7631e401881451add026606f814d1d32420c66f8153196d0246048887e800f3adc0034095a00a3d6a048c091134e0254001802d1902266a04ac0030a5e000c8848091137a02444e1897f012a07940f684f31335025627b8003069602541e590f10919025600a8091138e25bc4bf85b91ed625d428586e506e61ad445440938a56000a048c0030a62000c2978fa5016e268c01a899d09b2259a047cbf103ae026a043c30709d613cc119828501862fc406f809b184e03bc084843b011502162ef800281033e94001407f95ee00040018a8701022bd40168b01130e01fc1a5881f020e079c7ae86b112320dcc527407f800600b4580853100fd02060408b01010a2a1c0f680030b7211bc757408581022bf40048b008103005454381ed0b722bf47d586d30df23814237910509d101fe5438afd13e20b7c4c3407d9336288c6718b7480e73e0c416407183aa0e9202ac0551071017e60a83ff080a35e48028d7680bb06a41014057909e46043fc884b0dee212202ac4c51059014672081b71c463b9201dc52f000500be6d283ff1869006e52e899b116a447459e4017802e13ca00ac5310005001e6ef80d0800700ec1b980b7000209d417f8287064616e400185e1067205ba001c0090a66001c0048001064602dc13a8287054a000c2198117049a0682001c003002a0a1c15d800104ea02dc2dc837b02263d0c7258223020601cc4e083210036014413d80cd1fd205d200dc015000633b4094801b034200bc2539070805f43b487985d10af2140406080931d35006e764815a800f001c16e80090a65001e004853300360c840008375000e069c145827500e63132003c5d102a20c0c12483931936061c8be80070dfe1fb200dc3730646006c00185d1055a16ac04c401b8006015423d85af0012005419185b900ae2ff40ad902f0026006c2a980b7054a1bf4017405780060c8c0d082710006015400a803908f20424220806508be05c202ac01500060c8c2478129091a158408c83cb0682002402a8ec90a6501561858cba80a716f41b5403b8646045c0008f5d04e900be0c08f728023042404480a101120342006c10902fe03ba005c4790919000e00182a5001600440c7800d00ae04b4543886906450046006830f00ae002c17d8e4b06e609ca005c057001a16f4017800b06e61784348805c801700bc00882a9001a015c0058c7d0239002e02b802f001a0aa42de800b0bc231f419586b50cfe0b040e9810b013e36a403e82d51e9607041358299071602d402f807f053e119c677402f801a03c417f800d06e60aa4017810d0b7a1c0c36385e10d22422c83f85a50292068c191402f801a16f400885e10d220aa408687030d8e1964005908b08b600bc2d283cb0246065a017c37300ae023a008c0570022003400a842f0bc60aa42de85e10d6a00ec0e982d51e96027c19a85bd0bc21a44732888d005d00ee17f801180160054217800d0552015c2de830f021a014c4d88e4b07962ad438f832b21161abc6fc803b0b4a0bdc17a8091064602741e7811706e604fc1298623010e35a40cb812300a9002e00082750552015c07d80570226002c0008ccd034202dc2f0869118a60904145839306e6050c37e8116801702dc0018057002201c400685bb0342178435286911c021cac04080850aae002a042d07f02f5002e2dd85e10d22043418b86050dda19640428385071604fc8458053217a08341a785a3007614e41d986030016193c33b8f3d0b423c140c18ade81230b5c0f583ae810b16ec71085a1211502060d0811d024a02041c28a11065a0cc42f681790812062a038c057022600041b9832304ea027408b40118342053c001830900e20dcc543819f00020042038c14100022a1c02b8111199a0de40d5405780060242017c1c10c0a19f419582930532043c15c80c7010a0e3c353861e80430224062808b0b5e08c2001c00104ea)) (q (ReplayFast.packedGroup 6 0x7ec0a680b9001a2c2c0b9826104ae00c400f8cdb1a6e35dc10580ce803f02142d680b9001a2c2c00b80bf00760c0439883dd200a04dc00284eb007a012c2328a6704b23dc200ec001002e0074292803b03f60094613401d860204c40fd8e30802f0204006803b01722c2c010805f14ce007c00e8085002e402a00ed01b023e081200bc00d06b6007c04285ad004e007408f803d0172003458580bf007600541b783731b5a005c07f402786ea2fc2010c525003d005e1508056802307dc0fd8ddb018200747ba400d8076001400b825700620164130800d02d6059c03380b908020fec01081f7010a0fc42d58d8119ba32d469c848f003a039c01b820b002204dc1ee9015076210bc6c4825309d6112435c809b081d00861fd803b002e095c018800d02d6059c0a68015017200847498e61004e012c6af8cdd174e32d2013c03b07e100861fd84010076005c12b803104c20994006816b02ce019c06f8081029a02e40108027012a36ac1f98cb31aee336c69b83b10241009e02582bd009633746c78cb51ada0c9c0e5844d00a500861cf83750055005e200840707f6305c7218c188023009c1f98044801b003451e800d00760fc405c8001018e3a64119801703fa018c1ba8011026203b418c8bc90fe1005e01d83f1001a031c02288670496080477b80e301be09a40278c26801b00ec00a80b900020084101886709d6031c11982850136003407180df01de005c12581d904d1008605c802109d608cc04d81b501dd00860408021017234bc01d83f100d2037c03240699a5e0194076908309290196533831880430dd401d801501720004101886709d6031c0428233050a021c06181e3013616b400680211ee1015e868832e80a7035c153404b87f635e2012c0c700020c1c1f780250266029a022c7310089011e038905112fd01166138267000a10041fd8d80807b05a4037401387f6346a008ca671709003600c8001002603bc008800d008d004613380b8801b004c077811f003200f427980cd004e02b405480d901c202ac26d900906760034008837b033609845338bbd09c624b2011cbb907f60b3a009c01904ce004c00fc48f0b560212009c045091602e4009801f004602b401380190d0603642218065195602ac029830b04fa012c28f903480a7006400280b9015a009c01e83eb01c240cc1fd80dd016d011e0348358808b006424685ab04ce021200cc0150032011413e8013003e008c65580f1004e0c2c00080ad007602a40559035013e000c2da837502123b9477980b90046004c069825f04aa04ac0234045802a011401d80ad015616040518019004e004c1b980f100020fcc01e80a90046020406d814b06ea04ac07a80ef063a0f2c04d84f300aa014c1218056808b03c400c8001007600f405680a90102402406d8003008a3b94077837506b1012e011801f002632ac13e854a80330204056802700760fcc009801907c2309a00cc0a9007a005407880db0046052c00080ab073a02b4013803b07e613cc025835901de0c7477280b300aa014c00c404b811a00f4056802700760fcc02580e481b7026437a4091880e0692017c02f00a7101c1fd8c2e808f000c04f80ad015203bc24780511dca3e641b180b2807b037c05680a90156009c011801f002603dc1f5803b184e00541f0803d013e000c069808104060dec1ba80510e86042465580890b3100f606f8027015a03dc1f58c27002600ec1f0800101c6036c0548023003e020402982c7008e00f427581ff01360d64077403d8002037c00a8081201202a43d98acd184e0f2c06d8203013205cc0428005020616a42a58443081203e423780e9007a024402f40e984862ae2048c3890122237c074895c81f3266c59e85bd00be055438c8db90dce3db45c08a211fc22ac2023c02701ee02b41f580df007600540408053159a07f40fc8e9501f2021400285ab0b52123c2a5805d008d03e612f82551f32311c2474053a01202a43d9803b01be309c00080e3015a36b410882690142026410e848b0212026c275820306ea299c18287eb100a1fd441c8053105903de06f80f1815a009c39883eb184d03ae1ba8a6681ab309c00280990796000c01d80d501d600d437d882e81d7129459a86fb006903560018005013220d42528b38805b06cc5fd400b88c20fcc721800a800700b400140338066000a069d109000503460e68002819b0354001406b80d6000a065c3b700050116022800281930c7c00140c7838e000a062d0ad0005030688380028173374400140b59fbe000a059cc4b0005028e6ff800281431774001409f8b9a000a04ec07f115902661a9800280eb01fc3e94071a242258a02dca8707122592021c07f10e100f6518861b1455006641a80351bde20e2002c0030a5e0064002809d1839001600180191ba2095c01882611a76001419283f107de02f4585802502962f82002c003003202546e88baf0a62016c0388d95057e3f9c1f880bd200a360c13280431ade00f40028c7880e3118c2c2403d80ea00f403482ec80b702fc1f8404381d60f5458a4019807a362c1ff83f7183a360c1328d6f013e095c130910f006234ec6c88043003209fc0598d7b05a20b246ca8d610a6e145461c40199b160ffc60e803d04ae098469d83f71b06443c6c8804301760ed4018820b003a09946b783250032) (ReplayFast.packedGroup 5 0xf4002800300160dec0088023017602f406480cb0b0214d400d801f044e2f5c03d401f8fbe0c7408183131e361a3c344869f0dc21a4c2858fc30b3a2404486832911f5006e00380c500120084002800b06f6008c064801b010202ec06585530006027c72485bd042a3b74081831d00e6007a00dc00900062514172801b12a1008e003800300120204005837b0022027c0288082803711bc016401185e20bcc4e8817713a62724478846f13f5002e0038027007a002c008800500420314000809f184e0f6c01c90ef1d620664003809f0012008400280c50006080c04080510176032c2a980d5002e0242008c00701020024001809f01de1254247805107b616bc2d980af017602a405e8db30442032c2c086a904ee44ca005c0070102027c0108e49000a03140018001184e025c82583e101de012402880c901a20c7401190750fa9001e040839f0016137c0038a670042406c74a80110076137c80d83f103ca009426280351b3e0fec1044011801600040108a67016e20e402089a6800f002c26f839f0022299c003834d09c5001e1cf80070089004600584df073e1234084834d14ce138a005ca67073e002c00a80b7167a2814000899b14ba2ce4027801100360dec59a89bf1259013e59c8b3d140a02dc01a89710042012c416400b807613ac00580448023008404985bd0a260042009c0810026156400a8a0c8027004c0008559002a268a009c0130ab200545a140139fc6156400a80b71266008441a83610025012e178872b0e5a1ccc34586970d6a0c4c8448f16808b0c64002c267000900f612f8004806301340008031000a05b40d48eb08063001401d80a100620004245804d02da00f40458089036a43ba01ec00502da06d462380030406023c2754031800a0004245816d036a04d2015c2630009009e12a8004804b03bc02e80f280430264002401f90960dd4113807a803b01fc4584017816e0c6c855828c80270dec45d4011906a01b43fa400d89ee380430d86e9079630a45df4005800a0204006803b002a02e40008011079613cc802801307f6101c2738c1904ca095c6b6803100b202dc06e82351b1a070c00b8b0b1d26363a00bc58b00fa0a02008c081001a00ec05c840107f636041f88ebb161613c400e400d810200142008011017200345858017000a00761fd8d8108c611846c28c6d09c22cf200bc0170022003480d80b9161600ec00e800500960fec2038dab00ce007a00ec0b9003a003200fd0051831007600880eb04090046008801f001a02b400284eb07f6101c2308d8101da3062008c011003a007e2008004802307ec00b803b02ce0094008401d803a))) (q (q (ReplayFast.packedGroup 4 0x3f82006c5bd0019004600380170076006400d8021010200543f5849f131a264c02d8011048d006e00380170bc6008404080150fd6011c24f898d025e264a00cc007033a008410c4011800e0f540084017800e00843f580171336000c24f8996802f001c01084df0fd100461ba8042801f0e240d68cc504161cac396868b0d2e314c78b803704560184332400b909600a440a400980ea001e00080810016001c0018008800f02c4057807900ee008400383a506ea0dbc00786188013002c05280010042001c1ba800f0011002e01080110016080c01d8095000a005c1a8401186ea001a005c00b000a00ec04a8c268017002c01884f280170014077800b015202b400c909f0022000c04d84ea8023125402480210056001400380e506ea080a005c00706ea00841428009891e11ec077803b012a00840409187000a0004101831d0012030c85980d100aa00ba004c0210102461c0028203063a125401d8095000e0dcc09c87d517660ffc5dc4007800a001c000802100220024001899b0fd6002c035835103de02da008c033000d002e00380010102027c056830d184e001c04f800101020294825800b012e00c402680190056046c137837c8017001c04f8081000602a402880ee801300ec00380c5000a309c1e580070102027c00480211c92) (ReplayFast.packedGroup 3 0x141ea8013035e1fea009c013016e00a400840138042001424f8854800f001c01f400f800e209a006c00713f1002e0038b088013001c58c4005802a0044002849f092e00240058ba900422104001884e8017001424f80810042178c2e38013001620448c087f9155a1ca40078af28017004c2e383d509ee3f0c66386db07f60612004c081004200443fe88430006002c42d4005800e00540408005161a02744fe84f704360dec4924005800e2a1c040800515ee13dc00482d50436424405a8a008013001c010800d007e24741bd8008801b001c001801d06f624a2002c007150e00140408021001a20944fb83890096)) (q (ReplayFast.packedGroup 1 0x14004800b016e004404080290019000e002801300060084003800e8027004c0108003093e125c4164013810200840028013093e211a009c0210022) (ReplayFast.packedGroup 0 0x401d80130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25100 : (runProg 6 (evenMask 217) (s25100,get4 s25100 0) p25100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h44 h46 h54 h61 h64 h84 h94 h96 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s25100 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4812,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z805 u96 96),Z5472,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6799,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z3322⟩,⟨⟨Z267,Z4952,Z267,Z267⟩,⟨Z1072,(R Z5598 u96 96),Z1072,Z1072⟩,⟨(R Z2131 u107 107),(R Z7017 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3545⟩,⟨⟨Z436,Z5230,Z436,Z436⟩,⟨(R u121 Z1271 121),(R (R Z5760 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),Z7362,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3832⟩,⟨⟨Z621,(R (R Z5364 u43 43) u107 107),Z621,Z621⟩,⟨Z1554,Z5847,Z1554,Z1554⟩,⟨Z2874,(R Z7741 u28 28),Z2874,Z2874⟩,(R (R Z4387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z5490,Z859,Z859⟩,⟨Z1911,Z6848,Z1911,Z1911⟩,Z3373⟩,⟨⟨(R u7 Z314 7),(R Z4990 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1107 94),(R (R (R Z5624 u43 43) u96 96) u107 107),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u44 Z2258 44),Z7071,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3594⟩,⟨⟨Z480,Z5272,Z480,Z480⟩,⟨(R u94 Z1331 94),Z5786,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u116 Z2645 116),Z7454,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3877⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5386 u43 43) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1602 u96 96),Z5872,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2941 57),(R Z7788 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4883 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,(R (R Z5515 u96 96) u114 114),Z943,Z943⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6901,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3424⟩,⟨⟨(R u71 Z333 71),Z5029,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5646 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7191,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3707⟩,⟨⟨Z525,Z5289,Z525,Z525⟩,⟨(R u84 Z1422 84),(R (R (R Z5803 u43 43) u107 107) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2757,Z7532,Z2757,Z2757⟩,Z4039⟩,⟨⟨(R u7 Z713 7),Z5410,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6731,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3019 57),Z4661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4924 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5554 u43 43) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2021 71),Z6938,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472⟩,⟨⟨(R u71 Z366 71),Z5056,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5733,Z1212,Z1212⟩,⟨(R u44 Z2459 44),(R Z7254 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3780⟩,⟨⟨(R u44 Z564 44),Z5313,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u94 Z1474 94),Z5820,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2852,(R (R Z7647 u28 28) u104 104),Z2852,Z2852⟩,Z4251⟩,⟨⟨(R u71 Z749 71),(R (R Z5437 u96 96) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6756,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z810 u96 96),(R (R Z5476 u43 43) u107 107),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,Z3328⟩,⟨⟨Z272,Z4958,Z272,Z272⟩,⟨Z1076,(R Z5610 u96 96),Z1076,Z1076⟩,⟨(R Z2161 u46 46),(R Z7043 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3563⟩,⟨⟨Z453,(R Z5239 u96 96),Z453,Z453⟩,⟨(R u121 Z1279 121),(R Z5774 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2556 u114 114),(R Z7383 u104 104),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3858⟩,⟨⟨Z644,Z5374,Z644,Z644⟩,⟨Z1560,(R Z5854 u114 114),Z1560,Z1560⟩,⟨Z2878,(R Z7748 u28 28),Z2878,Z2878⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R Z5495 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1921,(R Z6858 u104 104),Z1921,Z1921⟩,Z3380⟩,⟨⟨(R u71 Z320 71),(R (R Z5012 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1119 94),(R Z5629 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7075,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3611⟩,⟨⟨Z486,Z5276,Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R (R Z5790 u43 43) u107 107) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2665,(R Z7463 u104 104),Z2665,Z2665⟩,Z3881⟩,⟨⟨Z679,(R Z5391 u114 114),Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6457,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2955 121),(R (R Z4596 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4890 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z5534,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z6906,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3441⟩,⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5708 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2430,Z7204,Z2430,Z2430⟩,Z3733⟩,⟨⟨(R Z544 u107 107),Z5295,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1429 84),(R (R Z5807 u43 43) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7588 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5418 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z6738 u28 28),Z1706,Z1706⟩,(R u57 Z3031 57),(R Z4691 u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4933,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R Z5560 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z2041 36),(R Z6961 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R Z5202 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5742 u114 114),Z1224,Z1224⟩,⟨(R (R Z2478 u46 46) u64 64),Z7294,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3786⟩,⟨⟨Z578,Z5319,Z578,Z578⟩,⟨(R u94 Z1481 94),(R Z5826 u114 114),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2856,(R Z7668 u104 104),Z2856,Z2856⟩,Z4284⟩,⟨⟨Z771,Z5454,Z771,Z771⟩,⟨(R u36 Z1771 36),(R Z6769 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z3233 u61 61) u64 64),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4832 u96 96) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z5480 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z6830,Z1898,Z1898⟩,Z3339⟩,⟨⟨Z291,Z4965,Z291,Z291⟩,⟨Z1088,(R Z5616 u96 96),Z1088,Z1088⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7048 u104 104),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3570⟩,⟨⟨Z461,Z5258,Z461,Z461⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5778 u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7427,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3862⟩,⟨⟨Z650,Z5378,Z650,Z650⟩,⟨Z1591,(R Z5858 u114 114),Z1591,Z1591⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7754 u28 28) u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4871 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5500,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6868,Z1928,Z1928⟩,Z3386⟩,⟨⟨(R u71 Z325 71),Z5020,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z5634 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7128 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3616⟩,⟨⟨Z490,(R (R Z5280 u43 43) u107 107),Z490,Z490⟩,⟨Z1384,(R (R Z5794 u43 43) u107 107),Z1384,Z1384⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7505,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3885⟩,⟨⟨(R u94 Z686 94),(R Z5397 u114 114),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,(R u121 Z2962 121),(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨Z87,Z4894,Z87,Z87⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5543,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1992 7),(R Z6922 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3447⟩,⟨⟨(R u7 Z341 7),(R Z5043 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5714,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2441,Z7220,Z2441,Z2441⟩,Z3756⟩,⟨⟨Z548,(R Z5300 u114 114),Z548,Z548⟩,⟨Z1436,(R (R Z5811 u43 43) u107 107),Z1436,Z1436⟩,⟨(R Z2771 u125 125),(R (R Z7592 u28 28) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4191⟩,⟨⟨(R u71 Z733 71),Z5424,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1723 36),(R Z6743 u104 104),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z3055 121),Z4732⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4942,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5574 u114 114),Z1046,Z1046⟩,⟨Z2054,(R Z6982 u28 28),Z2054,Z2054⟩,Z3505⟩,⟨⟨(R u65 Z418 65),Z5208,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5750,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7299,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3805⟩,⟨⟨(R Z594 u108 108),(R Z5327 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5838 u114 114),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2863,Z7697,Z2863,Z2863⟩,Z4311⟩,⟨⟨Z779,(R (R Z5464 u43 43) u107 107),Z779,Z779⟩,⟨(R (R Z1816 u100 100) u107 107),Z6779,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3257,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4837 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5485,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R Z6841 u28 28),Z1903,Z1903⟩,Z3353⟩,⟨⟨Z295,(R (R (R Z4982 u43 43) u96 96) u107 107),Z295,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5620 u43 43) u96 96) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u44 Z2254 44),Z7060,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3579⟩,⟨⟨Z470,(R (R Z5268 u43 43) u107 107),Z470,Z470⟩,⟨(R u94 Z1315 94),Z5782,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2635 u52 52),(R Z7444 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3873⟩,⟨⟨Z654,(R (R Z5382 u43 43) u107 107),Z654,Z654⟩,⟨Z1597,(R Z5862 u114 114),Z1597,Z1597⟩,⟨(R u57 Z2933 57),Z7770,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4545⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4875 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u114 114),Z5506,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6891 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3413⟩,⟨⟨(R u71 Z329 71),(R (R Z5024 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5640 u96 96) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2336,Z7142,Z2336,Z2336⟩,Z3665⟩,⟨⟨(R Z515 u43 43),Z5285,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,(R (R Z5799 u43 43) u107 107),Z1390,Z1390⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7524 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z5404 u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1692 65),Z6719,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4616 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5550,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),(R Z6927 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3458⟩,⟨⟨(R u71 Z361 71),Z5050,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z5722 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2450 u107 107),(R Z7248 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3764⟩,⟨⟨(R u44 Z555 44),Z5308,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1461,(R (R Z5815 u43 43) u107 107),Z1461,Z1461⟩,⟨Z2830,Z7605,Z2830,Z2830⟩,Z4226⟩,⟨⟨(R u71 Z742 71),Z5429,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z6751,Z1743,Z1743⟩,Z3071,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4947,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z5580,Z1058,Z1058⟩,⟨(R u121 Z2117 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3528⟩,⟨⟨(R u65 Z427 65),(R Z5216 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5756 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2512 57),(R Z7322 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827⟩,⟨⟨Z599,(R Z5344 u96 96),Z599,Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5842 u114 114),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2868,(R Z7734 u28 28),Z2868,Z2868⟩,Z4364⟩,⟨⟨Z795,Z5468,Z795,Z795⟩,⟨(R u36 Z1822 36),Z6786,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z3261 u125 125) u128 128),(R Z4807 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4813 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u96 96),(R (R Z5473 u43 43) u107 107),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1831 36),(R Z6801 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3323⟩,⟨⟨Z268,(R Z4953 u96 96),Z268,Z268⟩,⟨Z1073,(R (R Z5602 u96 96) u114 114),Z1073,Z1073⟩,⟨Z2136,Z7037,Z2136,Z2136⟩,Z3546⟩,⟨⟨Z440,Z5233,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5765,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2548 121),Z7367,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨Z625,Z5365,Z625,Z625⟩,⟨Z1555,Z5848,Z1555,Z1555⟩,⟨Z2875,(R (R Z7743 u28 28) u104 104),Z2875,Z2875⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5491,Z864,Z864⟩,⟨Z1914,Z6849,Z1914,Z1914⟩,Z3375⟩,⟨⟨(R u7 Z317 7),Z5002,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1110 94),(R Z5625 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7072 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3595⟩,⟨⟨Z481,Z5273,Z481,Z481⟩,⟨(R Z1338 u122 122),Z5787,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u116 Z2646 116),(R Z7456 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3878⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5387 u43 43) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1603 u96 96),Z5981,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 Z2946 57),(R Z7798 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R Z5516 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6902,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3425⟩,⟨⟨Z334,(R Z5030 u114 114),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5648 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2401,(R Z7192 u28 28),Z2401,Z2401⟩,Z3710⟩,⟨⟨Z540,Z5290,Z540,Z540⟩,⟨Z1423,(R (R (R Z5804 u43 43) u107 107) u114 114),Z1423,Z1423⟩,⟨Z2758,(R Z7547 u104 104),Z2758,Z2758⟩,Z4044⟩,⟨⟨(R u7 Z714 7),Z5411,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3020 57),(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4928 u43 43) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5556 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2022 71),Z6939,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3475⟩,⟨⟨(R u71 Z368 71),Z5193,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),Z5736,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u44 Z2461 44),Z7265,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3782⟩,⟨⟨Z573,(R Z5314 u96 96),Z573,Z573⟩,⟨(R u94 Z1475 94),Z5821,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2853,Z7652,Z2853,Z2853⟩,Z4255⟩,⟨⟨(R u71 Z751 71),(R Z5438 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6757,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3211,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z5477 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z6813 u104 104),Z1879,Z1879⟩,Z3331⟩,⟨⟨Z286,Z4961,Z286,Z286⟩,⟨Z1077,(R (R Z5611 u96 96) u114 114),Z1077,Z1077⟩,⟨Z2171,Z7044,Z2171,Z2171⟩,Z3564⟩,⟨⟨Z456,(R (R Z5241 u96 96) u114 114),Z456,Z456⟩,⟨(R u121 Z1280 121),(R Z5775 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7413 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3859⟩,⟨⟨Z646,Z5375,Z646,Z646⟩,⟨Z1562,(R Z5855 u114 114),Z1562,Z1562⟩,⟨Z2888,(R (R Z7749 u28 28) u104 104),Z2888,Z2888⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4868 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5496 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1922,Z6863,Z1922,Z1922⟩,Z3382⟩,⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R Z5630 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2295,(R Z7077 u104 104),Z2295,Z2295⟩,Z3613⟩,⟨⟨Z487,(R (R Z5277 u43 43) u107 107),Z487,Z487⟩,⟨(R Z1364 u28 28),(R (R Z5791 u43 43) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2697 116),(R Z7469 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3882⟩,⟨⟨Z680,Z5392,Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6465,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),(R (R (R Z4600 u43 43) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4891 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5536 u114 114),Z969,Z969⟩,⟨(R u7 Z1986 7),Z6910,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R Z5036 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2431,(R Z7205 u28 28),Z2431,Z2431⟩,Z3737⟩,⟨⟨(R Z545 u107 107),Z5296,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1430,(R (R Z5808 u43 43) u107 107),Z1430,Z1430⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7589 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4094⟩,⟨⟨(R u7 Z722 7),Z5421,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6739,Z1712,Z1712⟩,(R u57 Z3033 57),Z4704⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4935,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1023,Z5564,Z1023,Z1023⟩,⟨(R u36 Z2042 36),Z6964,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3500⟩,⟨⟨(R u1 Z396 1),Z5203,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1227 84),Z5743,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z7295,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3787⟩,⟨⟨Z583,Z5323,Z583,Z583⟩,⟨Z1485,Z5830,Z1485,Z1485⟩,⟨Z2859,(R Z7688 u28 28),Z2859,Z2859⟩,Z4303⟩,⟨⟨Z772,(R Z5458 u114 114),Z772,Z772⟩,⟨(R (R Z1813 u100 100) u107 107),Z6772,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4790 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4833 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z5481,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z6832,Z1899,Z1899⟩,Z3341⟩,⟨⟨Z292,(R Z4966 u96 96),Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5617 u43 43) u96 96) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7055,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3572⟩,⟨⟨Z462,(R Z5262 u114 114),Z462,Z462⟩,⟨(R (R Z1311 u28 28) u30 30),Z5779,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2613,Z7437,Z2613,Z2613⟩,Z3864⟩,⟨⟨Z651,Z5379,Z651,Z651⟩,⟨Z1592,(R Z5859 u114 114),Z1592,Z1592⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7760 u28 28) u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4872 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5501,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R Z6869 u104 104),Z1931,Z1931⟩,Z3388⟩,⟨⟨(R u71 Z326 71),(R (R Z5021 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5636 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7129 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3617⟩,⟨⟨Z491,(R (R Z5282 u43 43) u107 107),Z491,Z491⟩,⟨Z1386,(R (R Z5795 u43 43) u107 107),Z1386,Z1386⟩,⟨(R u116 (R (R Z2713 u100 100) u114 114) 116),Z7513,(R u116 (R (R Z2713 u100 100) u114 114) 116),(R u116 (R (R Z2713 u100 100) u114 114) 116)⟩,Z3886⟩,⟨⟨Z689,Z5398,Z689,Z689⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2963 121),(R (R Z4612 u43 43) u107 107)⟩⟩,⟨⟨⟨Z88,Z4896,Z88,Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5544,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1993 7),Z6923,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3451⟩,⟨⟨(R u7 Z342 7),(R Z5045 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5715,Z1182,Z1182⟩,⟨Z2443,Z7227,Z2443,Z2443⟩,Z3759⟩,⟨⟨(R u44 Z550 44),(R Z5301 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1440 84),(R (R Z5812 u43 43) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩,Z4195⟩,⟨⟨(R u71 Z736 71),(R Z5425 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1724 36),Z6748,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z3057 121),Z4741⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4944,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5575 u114 114),Z1049,Z1049⟩,⟨Z2083,Z6983,Z2083,Z2083⟩,Z3517⟩,⟨⟨(R u65 Z421 65),Z5212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5753 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z7300,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3806⟩,⟨⟨(R Z596 u108 108),Z5332,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5839 u114 114),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2864,Z7698,Z2864,Z2864⟩,(R (R Z4333 u43 43) u107 107)⟩,⟨⟨Z780,Z5465,Z780,Z780⟩,⟨(R Z1817 u107 107),Z6782,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3258 u125 125) u128 128),(R Z4800 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5486,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z6842 u28 28),Z1905,Z1905⟩,Z3355⟩,⟨⟨Z297,(R Z4983 u96 96),Z297,Z297⟩,⟨Z1103,(R (R (R Z5621 u43 43) u96 96) u107 107),Z1103,Z1103⟩,⟨(R u44 Z2255 44),Z7061,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3589⟩,⟨⟨Z473,Z5269,Z473,Z473⟩,⟨(R u94 Z1319 94),Z5783,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u116 Z2640 116),(R Z7446 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3874⟩,⟨⟨Z657,(R (R Z5383 u43 43) u107 107),Z657,Z657⟩,⟨Z1598,Z5864,Z1598,Z1598⟩,⟨(R u57 Z2935 57),(R Z7771 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4877 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5508,Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),Z6892,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3415⟩,⟨⟨(R u71 Z330 71),(R (R Z5026 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5641 u96 96) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7153 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3675⟩,⟨⟨(R Z517 u43 43),(R Z5286 u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1391,(R (R Z5800 u43 43) u107 107),Z1391,Z1391⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7526 u28 28) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4016 u43 43) u107 107)⟩,⟨⟨Z705,(R Z5406 u114 114),Z705,Z705⟩,⟨(R u65 Z1694 65),Z6720,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4619 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5551 u43 43) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2016 71),Z6934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3469⟩,⟨⟨(R u71 Z362 71),Z5052,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R (R Z5723 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2452 u107 107),(R Z7249 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3775⟩,⟨⟨Z557,Z5310,Z557,Z557⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5816 u43 43) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2836,(R Z7613 u104 104),Z2836,Z2836⟩,(R Z4231 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5433 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z6753,Z1756,Z1756⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4948,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z5582,Z1062,Z1062⟩,⟨(R u121 Z2119 121),Z7001,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3530⟩,⟨⟨(R u65 Z428 65),Z5217,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z5757 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2515 57),Z7332,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3828⟩,⟨⟨Z603,(R Z5345 u96 96),Z603,Z603⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5843,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2869,(R (R Z7736 u28 28) u104 104),Z2869,Z2869⟩,Z4367⟩,⟨⟨Z797,Z5469,Z797,Z797⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6788 u104 104),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R Z3263 u125 125),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4817 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R (R Z5474 u43 43) u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6808 u28 28),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z3325⟩,⟨⟨Z269,Z4956,Z269,Z269⟩,⟨Z1074,(R Z5606 u96 96),Z1074,Z1074⟩,⟨(R u44 Z2138 44),Z7038,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3548⟩,⟨⟨Z446,(R Z5237 u96 96),Z446,Z446⟩,⟨(R u121 Z1276 121),Z5766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2550 121),Z7377,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3837⟩,⟨⟨Z635,Z5371,Z635,Z635⟩,⟨Z1557,Z5851,Z1557,Z1557⟩,⟨Z2876,(R Z7745 u28 28),Z2876,Z2876⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4862 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,Z5492,Z881,Z881⟩,⟨Z1919,(R Z6851 u104 104),Z1919,Z1919⟩,Z3376⟩,⟨⟨(R u71 Z318 71),(R (R Z5003 u43 43) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5626 u96 96) u114 114),Z1114,Z1114⟩,⟨(R u44 (R u36 Z2260 36) 44),Z7073,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3596⟩,⟨⟨Z482,Z5274,Z482,Z482⟩,⟨Z1341,Z5788,Z1341,Z1341⟩,⟨(R u116 Z2647 116),Z7458,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3879⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5388 u43 43) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1604 u96 96),Z6041,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u57 Z2947 57),(R Z7824 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4592 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4887,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R Z5519 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6903,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5650 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2404,Z7195,Z2404,Z2404⟩,Z3712⟩,⟨⟨(R Z541 u107 107),(R Z5292 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1424,(R (R (R Z5805 u43 43) u107 107) u114 114),Z1424,Z1424⟩,⟨Z2761,(R Z7568 u28 28),Z2761,Z2761⟩,(R Z4072 u96 96)⟩,⟨⟨(R u7 Z716 7),Z5413,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3022 57),(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4929,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5557 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2023 71),(R Z6941 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3488⟩,⟨⟨(R Z386 u104 104),(R (R Z5199 u43 43) u107 107),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1220 84),(R Z5739 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2463,(R Z7267 u104 104),Z2463,Z2463⟩,Z3783⟩,⟨⟨Z574,Z5317,Z574,Z574⟩,⟨(R u94 Z1476 94),(R Z5823 u114 114),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2854,(R Z7655 u104 104),Z2854,Z2854⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z758,(R Z5441 u96 96),Z758,Z758⟩,⟨(R Z1763 u114 114),(R Z6759 u104 104),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3231,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4829 u43 43) u96 96) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5478 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6818,Z1885,Z1885⟩,Z3333⟩,⟨⟨Z288,Z4962,Z288,Z288⟩,⟨Z1079,(R Z5612 u96 96),Z1079,Z1079⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7045,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3566⟩,⟨⟨Z459,(R Z5242 u96 96),Z459,Z459⟩,⟨Z1282,(R Z5776 u114 114),Z1282,Z1282⟩,⟨(R (R Z2582 u52 52) u54 54),Z7416,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3860⟩,⟨⟨Z647,(R Z5376 u114 114),Z647,Z647⟩,⟨Z1566,(R Z5856 u114 114),Z1566,Z1566⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7751 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R (R Z4435 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4869 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R Z5497 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,(R Z6864 u104 104),Z1923,Z1923⟩,Z3384⟩,⟨⟨(R u71 Z322 71),Z5018,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5632 u96 96) u114 114),Z1129,Z1129⟩,⟨Z2310,(R Z7097 u28 28),Z2310,Z2310⟩,Z3614⟩,⟨⟨Z488,(R (R Z5278 u43 43) u107 107),Z488,Z488⟩,⟨Z1373,(R (R Z5792 u43 43) u107 107),Z1373,Z1373⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7491 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3883⟩,⟨⟨(R u94 Z681 94),Z5394,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6473 u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u121 Z2957 121),(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4892 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5540,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z6919,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3445⟩,⟨⟨(R u7 Z339 7),Z5040,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5710,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2435,Z7208,Z2435,Z2435⟩,Z3738⟩,⟨⟨Z546,Z5297,Z546,Z546⟩,⟨(R u84 Z1434 84),(R (R Z5809 u43 43) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7590 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4113⟩,⟨⟨(R u7 Z723 7),(R (R Z5422 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,Z6740,Z1718,Z1718⟩,(R u121 Z3045 121),Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4936,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5566 u114 114),Z1032,Z1032⟩,⟨Z2044,Z6973,Z2044,Z2044⟩,Z3501⟩,⟨⟨(R u1 Z398 1),Z5206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z5745,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7297 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3801⟩,⟨⟨Z584,Z5325,Z584,Z584⟩,⟨Z1487,Z5833,Z1487,Z1487⟩,⟨Z2860,(R Z7690 u28 28),Z2860,Z2860⟩,Z4307⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨(R Z1814 u100 100),Z6773,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z3235 u61 61) u64 64),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4835 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5482 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R Z6839 u28 28),Z1900,Z1900⟩,Z3351⟩,⟨⟨Z293,Z4977,Z293,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5618 u43 43) u96 96) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7056,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3574⟩,⟨⟨Z464,Z5264,Z464,Z464⟩,⟨(R Z1312 u28 28),Z5780,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2632,Z7438,Z2632,Z2632⟩,Z3866⟩,⟨⟨Z652,Z5380,Z652,Z652⟩,⟨Z1594,(R Z5860 u114 114),Z1594,Z1594⟩,⟨(R u116 Z2911 116),(R (R Z7762 u28 28) u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4873 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5502,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z6875 u104 104),Z1937,Z1937⟩,Z3390⟩,⟨⟨(R u71 Z327 71),(R (R Z5022 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5638 u96 96) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2332,(R Z7130 u28 28),Z2332,Z2332⟩,Z3619⟩,⟨⟨Z492,(R (R Z5283 u43 43) u107 107),Z492,Z492⟩,⟨Z1388,(R (R (R Z5796 u43 43) u107 107) u114 114),Z1388,Z1388⟩,⟨Z2719,(R Z7522 u28 28),Z2719,Z2719⟩,Z3983⟩,⟨⟨(R u94 Z690 94),Z5401,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1672 1),Z6716,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5545 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1995 7),Z6924,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3454⟩,⟨⟨(R u7 Z343 7),Z5047,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5716,Z1197,Z1197⟩,⟨(R Z2448 u107 107),Z7231,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3762⟩,⟨⟨Z551,Z5303,Z551,Z551⟩,⟨(R Z1443 u96 96),(R (R Z5813 u43 43) u107 107),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2826,(R Z7596 u28 28),Z2826,Z2826⟩,(R Z4204 u96 96)⟩,⟨⟨(R u71 Z739 71),Z5426,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1726 36),Z6749,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z3059 121),(R (R Z4742 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4945,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z5576 u114 114),Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z6985,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R (R Z5213 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R (R Z5754 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2507,(R Z7302 u104 104),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R Z597 u108 108),Z5339,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5840 u114 114),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2865,(R Z7713 u104 104),Z2865,Z2865⟩,(R (R Z4335 u43 43) u107 107)⟩,⟨⟨Z788,Z5466,Z788,Z788⟩,⟨(R u36 Z1819 36),(R Z6783 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4804 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5488 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z6843 u28 28) u104 104),Z1908,Z1908⟩,Z3357⟩,⟨⟨Z298,(R (R Z4985 u96 96) u114 114),Z298,Z298⟩,⟨(R u94 Z1104 94),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7063 u104 104),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3591⟩,⟨⟨Z476,Z5270,Z476,Z476⟩,⟨(R u94 Z1320 94),Z5784,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u116 Z2642 116),(R (R Z7448 u28 28) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3875⟩,⟨⟨Z663,(R (R (R Z5384 u43 43) u107 107) u114 114),Z663,Z663⟩,⟨(R Z1600 u96 96),Z5869,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2939 57),(R Z7777 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z5511 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6894,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3417⟩,⟨⟨(R u71 Z331 71),(R (R Z5027 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5642 u96 96) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7173,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3677⟩,⟨⟨(R Z518 u43 43),Z5287,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1392,(R (R Z5801 u43 43) u107 107),Z1392,Z1392⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7530 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4022⟩,⟨⟨(R u7 Z707 7),(R Z5407 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6724,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4620 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5552 u43 43) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2018 71),(R Z6936 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3470⟩,⟨⟨(R u71 Z363 71),Z5054,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5730,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2453 u107 107),(R Z7250 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3776⟩,⟨⟨(R u44 Z559 44),Z5311,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5817 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2842,Z7634,Z2842,Z2842⟩,Z4243⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5434 u43 43) u96 96) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6754 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u116 Z3106 116),Z4773⟩⟩,⟨⟨⟨Z247,Z4950,Z247,Z247⟩,⟨Z1067,Z5584,Z1067,Z1067⟩,⟨(R u121 Z2126 121),Z7002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3531⟩,⟨⟨(R u65 Z430 65),Z5220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z5758 u43 43) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2518 57),(R Z7355 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3829⟩,⟨⟨Z609,(R Z5350 u96 96),Z609,Z609⟩,⟨(R (R u94 Z1547 94) u96 96),Z5844,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2872,(R Z7738 u28 28),Z2872,Z2872⟩,(R Z4372 u96 96)⟩,⟨⟨Z799,Z5470,Z799,Z799⟩,⟨(R u36 Z1825 36),Z6794,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3319,Z4810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u96 96),(R (R (R Z5475 u43 43) u107 107) u114 114),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6810,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z3326⟩,⟨⟨Z270,(R (R Z4957 u43 43) u107 107),Z270,Z270⟩,⟨Z1075,(R (R (R Z5608 u43 43) u96 96) u107 107),Z1075,Z1075⟩,⟨(R u44 Z2151 44),Z7042,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3550⟩,⟨⟨Z452,(R (R (R Z5238 u43 43) u96 96) u107 107),Z452,Z452⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2551 121),(R Z7378 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨Z641,(R (R Z5373 u43 43) u107 107),Z641,Z641⟩,⟨Z1559,(R Z5853 u114 114),Z1559,Z1559⟩,⟨Z2877,(R Z7747 u28 28),Z2877,Z2877⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5494 u114 114),Z882,Z882⟩,⟨Z1920,Z6856,Z1920,Z1920⟩,Z3378⟩,⟨⟨(R u71 Z319 71),Z5010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 Z1116 94),(R Z5627 u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u44 Z2261 44),Z7074,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3606⟩,⟨⟨Z485,Z5275,Z485,Z485⟩,⟨Z1358,(R (R Z5789 u43 43) u107 107),Z1358,Z1358⟩,⟨(R u116 Z2649 116),Z7461,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3880⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5389 u43 43) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,Z6321,Z1614,Z1614⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4889 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),Z5532,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6905,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3428⟩,⟨⟨(R u7 Z336 7),Z5033,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5652 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2429,Z7203,Z2429,Z2429⟩,Z3713⟩,⟨⟨(R Z543 u107 107),Z5294,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1428 84),(R (R (R Z5806 u43 43) u107 107) u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2764,(R Z7578 u28 28),Z2764,Z2764⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),Z5416,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z6737,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3029 57),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4932,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5558 u43 43) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2033,Z6950,Z2033,Z2033⟩,Z3489⟩,⟨⟨(R u1 Z389 1),Z5200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z5741 u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2472 44),(R Z7273 u104 104),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3784⟩,⟨⟨Z577,(R (R Z5318 u43 43) u107 107),Z577,Z577⟩,⟨(R u94 Z1478 94),(R Z5825 u114 114),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2855,Z7659,Z2855,Z2855⟩,(R (R Z4280 u43 43) u107 107)⟩,⟨⟨Z770,(R Z5442 u96 96),Z770,Z770⟩,⟨(R (R Z1764 u100 100) u114 114),Z6764,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R Z3232 u61 61) u64 64),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4830 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R Z5479 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6822,Z1893,Z1893⟩,Z3335⟩,⟨⟨Z289,Z4964,Z289,Z289⟩,⟨Z1082,(R Z5615 u96 96),Z1082,Z1082⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7046,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3568⟩,⟨⟨Z460,(R Z5245 u96 96),Z460,Z460⟩,⟨Z1288,(R Z5777 u114 114),Z1288,Z1288⟩,⟨(R Z2585 u54 54),Z7423,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3861⟩,⟨⟨Z649,Z5377,Z649,Z649⟩,⟨Z1579,(R Z5857 u114 114),Z1579,Z1579⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7753 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4437 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z5498 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,Z6866,Z1924,Z1924⟩,Z3385⟩,⟨⟨(R u71 Z324 71),Z5019,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5633 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7118 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z489,(R (R (R Z5279 u43 43) u107 107) u114 114),Z489,Z489⟩,⟨Z1379,(R (R Z5793 u43 43) u107 107),Z1379,Z1379⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7503,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3884⟩,⟨⟨(R u94 Z684 94),Z5395,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6549 u28 28) u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),(R (R Z4608 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4893 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R (R Z5542 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3446⟩,⟨⟨(R u7 Z340 7),(R Z5042 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2437,(R Z7217 u28 28),Z2437,Z2437⟩,Z3739⟩,⟨⟨Z547,(R Z5298 u114 114),Z547,Z547⟩,⟨(R u84 Z1435 84),(R (R Z5810 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7591 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4116⟩,⟨⟨(R u7 Z725 7),Z5423,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z6741,Z1720,Z1720⟩,(R u121 Z3048 121),Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4941,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5569,Z1044,Z1044⟩,⟨(R u36 Z2047 36),Z6976,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),Z5207,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7298,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3803⟩,⟨⟨Z593,Z5326,Z593,Z593⟩,⟨(R Z1499 u125 125),Z5835,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2862,(R (R Z7692 u28 28) u104 104),Z2862,Z2862⟩,Z4308⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6774 u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3254,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4836 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5483,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z6840 u28 28),Z1902,Z1902⟩,Z3352⟩,⟨⟨Z294,Z4978,Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5619 u43 43) u96 96) u107 107) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7059,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3575⟩,⟨⟨Z469,Z5266,Z469,Z469⟩,⟨(R (R Z1314 u28 28) u30 30),Z5781,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2634 u52 52),Z7443,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨Z653,Z5381,Z653,Z653⟩,⟨Z1595,(R Z5861 u114 114),Z1595,Z1595⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7769,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4874 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5504,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6889,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3412⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5023 u43 43) u107 107) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5639 u96 96) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2334,(R (R Z7132 u28 28) u104 104),Z2334,Z2334⟩,Z3620⟩,⟨⟨Z514,(R (R Z5284 u43 43) u107 107),Z514,Z514⟩,⟨Z1389,(R (R Z5798 u43 43) u107 107),Z1389,Z1389⟩,⟨Z2735,(R Z7523 u28 28),Z2735,Z2735⟩,Z3991⟩,⟨⟨(R u94 Z692 94),(R Z5403 u114 114),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1689 65),Z6717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5549,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1996 7),Z6925,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3456⟩,⟨⟨(R u7 Z344 7),Z5049,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R (R (R Z5719 u43 43) u107 107) u114 114),Z1202,Z1202⟩,⟨(R Z2449 u107 107),Z7241,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3763⟩,⟨⟨(R u44 Z553 44),Z5305,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1447,(R (R Z5814 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2827,Z7597,Z2827,Z2827⟩,(R (R Z4219 u43 43) u107 107)⟩,⟨⟨(R u71 Z740 71),Z5428,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z6750,Z1729,Z1729⟩,(R Z3069 u107 107),Z4743⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z5579,Z1056,Z1056⟩,⟨(R u121 Z2115 121),(R Z6987 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3524⟩,⟨⟨(R u65 Z424 65),Z5214,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5755 u43 43) u107 107) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2509 57),Z7313,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3826⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5343 u43 43) u96 96) u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5841 u114 114),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2866,(R Z7733 u28 28),Z2866,Z2866⟩,Z4359⟩,⟨⟨Z791,(R Z5467 u114 114),Z791,Z791⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6785,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R (R Z3260 u125 125) u128 128),Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4859 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5489,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,(R Z6845 u28 28),Z1909,Z1909⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R Z4989 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R Z5623 u43 43) u96 96) u107 107),Z1105,Z1105⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7070,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3593⟩,⟨⟨Z479,(R Z5271 u114 114),Z479,Z479⟩,⟨(R u94 Z1326 94),Z5785,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u116 Z2644 116),Z7453,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3876⟩,⟨⟨(R Z673 u30 30),(R (R Z5385 u43 43) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1601 u96 96),Z5871,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2940 57),Z7779,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5512 u43 43) u96 96) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z6896 u104 104),Z1957,Z1957⟩,Z3422⟩,⟨⟨(R u71 Z332 71),(R (R Z5028 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5645 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7188,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3696⟩,⟨⟨Z522,Z5288,Z522,Z522⟩,⟨Z1393,(R (R (R Z5802 u43 43) u107 107) u114 114),Z1393,Z1393⟩,⟨(R (R Z2744 u54 54) u61 61),Z7531,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4027 u114 114)⟩,⟨⟨(R u7 Z710 7),Z5408,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z6726 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3018,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5553 u43 43) u107 107) u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2019 71),Z6937,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3471⟩,⟨⟨(R u71 Z365 71),Z5055,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5732 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2454,(R (R Z7252 u28 28) u104 104),Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u44 Z561 44),Z5312,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2843,(R Z7645 u28 28),Z2843,Z2843⟩,Z4248⟩,⟨⟨(R u71 Z748 71),(R Z5435 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),Z6755,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4775 u43 43) u107 107)⟩⟩,⟨⟨⟨Z263,Z4951,Z263,Z263⟩,⟨Z1070,Z5586,Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z7006,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3534⟩,⟨⟨(R u65 Z431 65),Z5227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z5759 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2544 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨Z620,(R Z5351 u96 96),Z620,Z620⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,⟨Z2873,(R Z7740 u28 28),Z2873,Z2873⟩,(R (R Z4386 u43 43) u107 107)⟩,⟨⟨Z802,Z5471,Z802,Z802⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6795,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z3321,Z4811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25100 ok25100)
