import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33583 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900883859898412) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1008922871206674460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 8456585274) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 137999044624410) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 1008923973604081750) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 1008900881645305900) (lf 24741897609229) (lf 24741897609229)) (node (lf 941365585509941392) (lf 1117010368754810966) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 1130511271360757822) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 1008905281033994292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675210) (lf 14227947604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326251) (lf 747682203089190932) (lf 3326251) (lf 3326251))) (node (node (lf 981871590588432522) (lf 9150611964845915668504) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197630113) (lf 1008906380545622070) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258181) (lf 1130491476527284232) (lf 7047258181) (lf 7047258181)) (node (lf 3342687) (lf 93469628776486) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 963870384875814966) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 123152416636956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 918839884214009920) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 1130525562998865952) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 1117015862219309152) (lf 385041) (lf 385041)) (node (lf 846773498580074636) (lf 100067638165556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134419) (lf 16644636792) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 1130525565817438282) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 83569997725720) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 1035927976698921014) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 126458199326806) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 573460) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 954862082686615580) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1008911876090232890) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1130491476795719692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408249) (lf 104465013653546) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 136348502523962) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 100067101294636) (lf 11208532105) (lf 11208532105)) (node (lf 990906280989720716) (lf 9150566950839874437184) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130743) (lf 1130511269750145062) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 136348771008632) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 8043645206227906461748) (lf 11745452199) (lf 11745452199)) (node (lf 5839052823) (lf 125358016593996) (lf 5839052823) (lf 5839052823)) (node (lf 3211543) (lf 91268592222216) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768341) (lf 109961364357144) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565801316524) (lf 864791192469504054) (lf 105565801316524) (lf 105565801316524)) (node (lf 1004422578034032798) (lf 126458467762266) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342661) (lf 8191210135125922136086) (lf 3342661) (lf 3342661))) (node (node (lf 35736342732825) (lf 116553870163996) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377215173) (lf 1035940071326974010) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 137999715434516) (lf 136904835899593) (lf 136904835899593)) (node (lf 83571943637016) (lf 122059347443786) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 9739988966106397196292) (lf 13691347020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 9150503889449974857772) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 1116998269160849472) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1130534359763107882) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 7084324427007554584600) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 7896161325630509187124) (lf 12953460881) (lf 12953460881)) (node (lf 6510256153) (lf 9150548947436481200212) (lf 6510256153) (lf 6510256153)) (node (lf 3178785) (lf 87970325725196) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 116560447045686) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214564843680) (lf 15301689444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 8781505947684724785178) (lf 3342673) (lf 3342673))) (node (node (lf 1008894837821472912) (lf 117661166649372) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736550504854511622) (lf 1035947767908483130) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 630829) (lf 16845553686) (lf 630829) (lf 630829)) (lf 105562444922908)))) (node (node (node (node (lf 286731) (lf 11543863340) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 116556688949276) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 918844288031883328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1130531060154433562) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 1117010364392734806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 9150611975841031946284) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1026943873765376096) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 810731504266543128) (lf 29139004465171) (lf 29139004465171)) (node (lf 134152566751396) (lf 12080463924) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101305051) (lf 1117009264277127252) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 999883785980035092) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 10201415704) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 1035927976967716918) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425509) (lf 1130500272620437512) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457383) (lf 11140644902) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 12214951990) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 15435874332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167947789) (lf 8412670166292385923136) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 1130500274499485732) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 15301959780) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 109963242848308) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 8265096220299510841420) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 1130534362313244752) (lf 3326221) (lf 3326221))) (node (node (lf 100615582834835) (lf 900825488791437336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 100064014319670) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105784551419033653416149022) (lf 117656200757334) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 15570108436) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 12080021532) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512599404548) (lf 12885426234) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394278) (lf 1130500272888872972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539321) (lf 122057602613296) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 981890281211904064) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 94566456180780) (lf 15637733513) (lf 15637733513)) (node (lf 6376005711) (lf 123158187999296) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 1130525563401519142) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7600842271574581133446) (lf 864774695634042904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 864790092957876276) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809366) (lf 1035940072937799756) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326231) (lf 122054918258696) (lf 3326231) (lf 3326231))) (node (node (lf 2214797335) (lf 918817893981454360) (lf 2214797335) (lf 2214797335)) (node (lf 35738356244511) (lf 13423263798) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 136354072559706) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 91269800181786) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293657) (lf 136347495383068) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 112158642372666) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 2007060) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83572212318232) (lf 130857453863016) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1188963496839159814) (lf 981901276328181844) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 8486457131592242069548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 13691846732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058959936684220) (lf 1130514568956166192) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805715081) (lf 8412490000317058220056) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248285167640) (lf 9150566961834990714964) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3195173) (lf 104463000387596) (lf 3195173) (lf 3195173))) (node (node (lf 50029725442067) (lf 117657945423896) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015575691422) (lf 8412679167994082541622) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 15435907174) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 104464342564896) (lf 3178841) (lf 3178841))) (node (node (lf 1008911880453030032) (lf 13422641180) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595131529) (lf 119855223881786) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 1130514567211335702) (lf 69826438324271) (lf 69826438324271)) (lf 119856096296988)))) (node (node (node (node (lf 548899) (lf 1008905281906409524) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 14362001436) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 1008916280579457088) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 1130496975696117792) (lf 2023603) (lf 2023603))) (node (node (lf 774698310208405636) (lf 119856096428122) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 94566456573996) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586627) (lf 123158725116000) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 1130525565414785092) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 8412535036313332006936) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 864791188308705334) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 9150566962934502342742) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 87965628104724) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 109962705862684) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 100064014712886) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004452) (lf 1130514566271811592) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342703) (lf 127554489745446) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 105557411708935) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 16643981340) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 954868682575216704) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 1130514568150859812) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1117019160485757030) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1008905279020417076) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364932) (lf 117661435084876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260687) (lf 675614712372822024) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 864774699795087384) (lf 118209782145171) (lf 118209782145171)) (node (lf 32439015923739) (lf 7896071254737473241142) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 8486511200076538052698) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 1071961172301299732) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 981884780365135900) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 117661166649402) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 137998105100300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359103) (lf 111063425695806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 105561572507659) (lf 73735) (lf 73735)) (node (lf 15637815433) (lf 954873083708735532) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 125357211287616) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284712) (lf 16845717546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3288473613) (lf 981868287690506264) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 1008916279774150708) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568553951382) (lf 136353133035596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277083) (lf 747674506507747340) (lf 3277083) (lf 3277083))) (node (node (lf 1677893641) (lf 7896161310237346398232) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705567) (lf 8265060179407863906358) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490641) (lf 125359358771296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 96767358402586) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 954868679756480540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7822338331541218279556) (lf 1117009263874179130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181459499) (lf 138003608223764) (lf 7181459499) (lf 7181459499)) (node (lf 1035911486239457304) (lf 8191291221909447508030) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 7379382255801213173892) (lf 14228185172) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 954857687458938924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912858317001) (lf 116561655185492) (lf 114912858317001) (lf 114912858317001)) (node (lf 1720444884563509310) (lf 16845881406) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027071633) (lf 774702707247513624) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 9150593983432754987092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 130851279847436) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 8412697165899917639704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 8265123229802647207990) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 16643981418) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 7453340377673756033056) (lf 3391835) (lf 3391835))) (node (node (lf 2886000675) (lf 1008918473160097820) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 123153758814266) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040902862) (lf 1130491477735243802) (lf 16040902862) (lf 16040902862)) (lf 229387)))) (node (node (node (node (lf 1597573) (lf 1116991672695062580) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1117012562409111580) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 109964048711744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 1130511269347491872) (lf 1859795) (lf 1859795))) (node (node (lf 918828891447050372) (lf 119856096591962) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846773498580123812) (lf 7084369478396991160372) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 125357748371556) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 138003608223814) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 864774695634288664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512780695877238806) (lf 963870381587251254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 9150593984532266614870) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 11408850964) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 819754091852234780) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 918839882200645690) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 8781505954281794551846) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 119856096297018) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793800333) (lf 963875881829974080) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 1130500274633703462) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 16644104312) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 98964502691892) (lf 11879702699) (lf 11879702699)) (node (lf 5839151175) (lf 1008918473831350348) (lf 5839151175) (lf 5839151175)) (node (lf 3195157) (lf 5682272789415183171592) (lf 3195157) (lf 3195157))) (node (node (lf 7896026202252887867526) (lf 1008916277895102488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414162721943142426) (lf 8486367065097252634678) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 1008926171754922074) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 12214255644) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 13422805050) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 1130534357749841932) (lf 15638257893) (lf 15638257893)) (node (lf 3506559) (lf 127556503011396) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122439) (lf 1638539) (lf 1122439) (lf 1122439)) (node (lf 127554490237064) (lf 8265060173910305767468) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027448523) (lf 12885770304) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 1130514568553513002) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 10200776728) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 8412634130898297126964) (lf 11879702701) (lf 11879702701)) (node (lf 8120967255) (lf 8265105231896812109908) (lf 8120967255) (lf 8120967255)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773))) (node (node (lf 10738671766) (lf 8486457120597125791768) (lf 10738671766) (lf 10738671766)) (node (lf 96114251522628260181950494) (lf 112162400469046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1153045214564942032) (lf 15033253984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178833) (lf 130852219371546) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454623) (lf 12885426204) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 14362001466) (lf 56630687883331) (lf 56630687883331)) (node (lf 876621) (lf 1130493676490096662) (lf 876621) (lf 876621)) (node (lf 98965106622492) (lf 8781695136252470034526) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 352267) (lf 116557561708628) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 9150548925446248644652) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1008923977697722454) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248821441) (lf 16846028880) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 7527082313574408159256) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 9150611997831264501844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 720658405899026452) (lf 3195179) (lf 3195179))) (node (node (lf 86871821664394) (lf 8412724187497681911832) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421873) (lf 981884782781349942) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 104464611000356) (lf 3162463) (lf 3162463))) (node (node (lf 15235063971) (lf 13690830876) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 126450951569466) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1130500273828397082) (lf 131407076245678) (lf 131407076245678)) (lf 9329164316))))) (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1026937269984591900) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 16643981370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 1130514567479771162) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 1026938371845161046) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 123156845821996) (lf 3020251173) (lf 3020251173)) (node (lf 1008921229322190992) (lf 117661166977110) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3219847) (lf 138001460543550) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 8412526029114077249560) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 1026919678201331764) (lf 169328347742228) (lf 169328347742228)) (node (lf 9224371956933029675162) (lf 116556689129556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 10334978068) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 1026904286380720152) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194305052832) (lf 1026920777712959542) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258149) (lf 1130493675550572552) (lf 7047258149) (lf 7047258149)) (node (lf 3490145) (lf 96768163708966) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 981884783653765174) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 112163071557696) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 1130534359092019232) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 123154363039840) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1638526) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 1130534361910591562) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 10201022488) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 100062672142390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451359) (lf 9150621006130030886998) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 13556596756) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 981883680853491740) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064244931) (lf 1026926274868150330) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 1130493675819008012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 122057199960106) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 918839886428602432) (lf 9463472261) (lf 9463472261)) (node (lf 15637733541) (lf 918828887084318764) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 981890280339488832) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 137999849930790) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433759) (lf 774702701744455704) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8265006135112823734324) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 104462731952136) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 7822338305145354944536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 918844287360794678) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1035947769519194202) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 87971265249306) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 119852807700508) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 112157300195386) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016101) (lf 137999849668628) (lf 16712016101) (lf 16712016101)) (node (lf 83572212072472) (lf 130855843250256) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 9739988966106397196292) (lf 1117004867103031372) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 918828890439909420) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 963882483865796684) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 16845766704) (lf 2105533) (lf 2105533))) (node (node (lf 10805715085) (lf 900814493674995736) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8043735278220454035508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120868889) (lf 963886876946251860) (lf 8120868889) (lf 8120868889)) (node (lf 3211553) (lf 720652910891106316) (lf 3211553) (lf 3211553))) (node (node (lf 32437673631771) (lf 8265105198911463276568) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550622) (lf 9150539923744552026166) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214430625952) (lf 125352782151780) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3391829) (lf 91270202834976) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079192) (lf 119860189937692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768159698950) (lf 119853881704506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1130507970141470742) (lf 1957999) (lf 1957999)) (lf 13422911516)))) (node (node (node (node (lf 548875) (lf 1116987274648551468) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1008923970718318620) (lf 15369281699) (lf 15369281699)) (node (lf 981897982156300482) (lf 954873085050912832) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056439) (lf 1130534358689366042) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 117656804900950) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 123158724952160) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 1130531062570352702) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122323) (lf 819738698957897752) (lf 46732801122323) (lf 46732801122323)) (node (lf 134153036538020) (lf 136351522422836) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832853205) (lf 8265123247394833252438) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 747685501624123412) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 136349643374616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027620231053472) (lf 126456051843126) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 125909316706469) (lf 16845438984) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162479) (lf 111061815083046) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7158066364012550996100) (lf 1116992772206690358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 126452293746716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 954868681233039424) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 16845668388) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 918833285130829876) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 116561923440716) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 1130531064717836382) (lf 3162383) (lf 3162383))) (node (node (lf 118207768879251) (lf 7822284261949826400280) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 900825490804703286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424664121374) (lf 136353804124246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 15972810772) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 1116991671687872540) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565910645915652) (lf 1116998268757737530) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1071984270166999206) (lf 16845471756) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3187075) (lf 127555160834096) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1035933476740448320) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 7822284272944942678060) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 1130531060959739942) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 109961363554328) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 954873084245606452) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 13691076684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 127552476479496) (lf 3162395) (lf 3162395))) (node (node (lf 1677910025) (lf 112160387203096) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956091) (lf 109963377623094) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510223393) (lf 14630764634) (lf 6510223393) (lf 6510223393)) (node (lf 3293511) (lf 93468823470106) (lf 3293511) (lf 3293511))) (node (node (lf 87045020344130017658339344) (lf 8456192028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 963886874261880890) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960547) (lf 138001460477972) (lf 7449960547) (lf 7449960547)) (node (lf 109961364430872) (lf 999903577189695550) (lf 109961364430872) (lf 109961364430872)))) (node (node (node (lf 13490004101) (lf 1008922873824018516) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267570048622602) (lf 954857686116761644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513254010252525584) (lf 963886881912307796) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 69826438225983) (lf 1130517867491098672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 8486276976612030644248) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 9150539922645040398388) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 981901275455766612) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 9395814412) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 9150548914451132366872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 963870382929657910) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 136354877866086) (lf 6913024035) (lf 6913024035)) (node (lf 3277145) (lf 114359947362336) (lf 3277145) (lf 3277145))) (node (node (lf 1335331) (lf 1638428) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 123152416636986) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503516619794991923246) (lf 1130517865746268182) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154631229468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 1026940568519524380) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 109964048547904) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 1130500274231050272) (lf 2056419) (lf 2056419))) (node (node (lf 918813498284261508) (lf 14630871130) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 1035953272043389028) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 46731190509573) (lf 819738702179123224) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 109963377066038) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 981902374967394390) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 11006148628) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 954857684640038940) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 12214845494) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1130517864806744072) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3482023) (lf 130853024677926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 105557411708939) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 1032220) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849485) (lf 8412679173491640680512) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 1130525563267301412) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 1106026) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1026919677798334516) (lf 4228243495) (lf 4228243495)) (node (lf 134155184283844) (lf 119860458373196) (lf 134155184283844) (lf 134155184283844)) (node (lf 3293455) (lf 693629111150739464) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 918844285347528728) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814629418) (lf 8043645207327418089526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 1008926170412744794) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440961) (lf 87970996813846) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 1008906378532012060) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 119860189937722) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1130514566540247052) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 114361960628286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 105562445430848) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 963880282963492908) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 1026926276613275712) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477940) (lf 1130507971483648042) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957261) (lf 1008889885857382424) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 13423247412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510272597) (lf 13691240524) (lf 6510272597) (lf 6510272597)) (node (lf 3293467) (lf 9395404812) (lf 3293467) (lf 3293467))) (node (node (lf 2214797321) (lf 8043735262827291246616) (lf 2214797321) (lf 2214797321)) (node (lf 96111964126363120197550110) (lf 8412634131997808754742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 9150612004428334268512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 104463939911706) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972785569808) (lf 963875879145439260) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412634141899923931268) (lf 116556688949306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 138004682096660) (lf 7181262891) (lf 7181262891)) (node (lf 10201653272) (lf 8781695118660283990078) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1138699) (lf 14227767307) (lf 1138699) (lf 1138699)) (node (lf 95669055742090) (lf 8265105209906579554348) (lf 95669055742090) (lf 95669055742090)) (node (lf 123709085573325) (lf 14228717652) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884026638398) (lf 16845930564) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027202705) (lf 810731499703140376) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 8265123228703135580212) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 1008922873220038740) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 7453340366678639755276) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 119856968712216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 8486484158687564480566) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1032298) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 7674701306558673305632) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 1026932871938015260) (lf 11208532131) (lf 11208532131)) (node (lf 127556839309448) (lf 125351439925306) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040902830) (lf 1130493676758532122) (lf 16040902830) (lf 16040902830)) (lf 1138716)))) (node (node (node (node (lf 1138823) (lf 864791188308672523) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 119855223881756) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436448843) (lf 7822338327135587500096) (lf 5436448843) (lf 5436448843)) (node (lf 1859763) (lf 137999447277600) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 123154631311456) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 15436677222) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 138004279394374) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840614172431630340) (lf 954846689523875864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 981884780365168694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701915) (lf 125358687682646) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 11811553300) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 98959939239964) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 954868679756480570) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616163) (lf 137998104690700) (lf 61029942616163) (lf 61029942616163)) (node (lf 3539315) (lf 999890383050162214) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630618117) (lf 9329000506) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 810742498040643628) (lf 127005875364007) (lf 127005875364007)) (node (lf 990906280989769924) (lf 8265123235300205346880) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986667575) (lf 16443031590) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695883) (lf 16644137080) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 900825490670485556) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 123158993305676) (lf 6376054855) (lf 6376054855)) (node (lf 3227925) (lf 82472499068936) (lf 3227925) (lf 3227925))) (node (node (lf 7896026205551489900678) (lf 1026930676404617240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 864791191127326774) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973726) (lf 1026940568922259546) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178821) (lf 122055857782806) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 1116992771199516700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 981896874993221690) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 137998775795732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539327) (lf 14898937926) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 13422878846) (lf 1237127) (lf 1237127)) (node (lf 127555161342088) (lf 8412634126500250615852) (lf 127555161342088) (lf 127555161342088)) (node (lf 14966989007) (lf 105561572851776) (lf 14966989007) (lf 14966989007)) (node (lf 2105595) (lf 1130517867088445482) (lf 2105595) (lf 2105595))) (node (node (lf 3288604689) (lf 1116976278524887064) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 918833287144243252) (lf 12953460911) (lf 12953460911)) (node (lf 6510272537) (lf 8412679184486756958292) (lf 6510272537) (lf 6510272537)) (node (lf 3440925) (lf 84671790792716) (lf 3440925) (lf 3440925))) (node (node (lf 10268885128) (lf 116558433779736) (lf 10268885128) (lf 10268885128)) (node (lf 106115691372719) (lf 918834387998048310) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714698912) (lf 136354475212896) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211601) (lf 7231979445490303877146) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454617) (lf 1116998268757737500) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 117656200593466) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 876589) (lf 1130494776001740822) (lf 876589) (lf 876589)) (lf 100059182235655))) (node (node (node (lf 614411) (lf 981902375571374166) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 1026938376207237206) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303889002688) (lf 16846143582) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812127763) (lf 7822230218754297856024) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 9150566944242804670516) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1026937271729553492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 10066509844) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 123155503644696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258211) (lf 137997836255240) (lf 7047258211) (lf 7047258211)) (node (lf 3211615) (lf 114360215797796) (lf 3211615) (lf 3211615))) (node (node (lf 11476983971) (lf 1117004865827602460) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 15435874362) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 16845586458) (lf 974931) (lf 974931)) (lf 864785695783780396))))) (node (node (node (node (node (lf 286725) (lf 94567328989228) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 116555346771996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 1032250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1130517866014703642) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1026915280154820652) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 1026940575230492762) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 1130514569895690302) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574692) (lf 125356405981236) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224362949183415074970) (lf 136353669906516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 855768595756695572) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 126454038577176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151792) (lf 125356540198966) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139018789) (lf 1130494775062216712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 104464745218086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1008906381418037302) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 125351439925276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 1130494776941264932) (lf 2007253) (lf 2007253))) (node (node (lf 385055) (lf 123154631475296) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 819754096684089396) (lf 3288719403) (lf 3288719403)) (node (lf 5704933397) (lf 136352864649336) (lf 5704933397) (lf 5704933397)) (node (lf 3260685) (lf 1130525566220091472) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546404981246148614) (lf 1116976278525132824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 12214288438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418639) (lf 1035945570495938646) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506491) (lf 13959299092) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 1008905279020367900) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1035933474257109050) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1130494775330652172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3449251) (lf 127554758180906) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 954868683447631936) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 981879282807029804) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 1130514568285077542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 810731499300290584) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 1026932873683042380) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 9127378952) (lf 3277079) (lf 3277079))) (node (node (lf 1677910037) (lf 8265060162915189489688) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244535) (lf 1026930678417883190) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 14630600794) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 7010483408616565243930) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732817) (lf 7114014748) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571875973) (lf 13690830906) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241481) (lf 138000118136852) (lf 15638241481) (lf 15638241481)) (node (lf 774702707851493400) (lf 127558247841886) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1188959098322862084) (lf 963886877550231636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831894059) (lf 7896161321232462676012) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978771065200842) (lf 1008918480139583564) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007229) (lf 1130507971886301232) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 7822194189957278826520) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 8120967193) (lf 8412697198885266473044) (lf 8120967193) (lf 8120967193)) (node (lf 3244321) (lf 91268860657676) (lf 3244321) (lf 3244321))) (node (node (lf 50029859676187) (lf 8412679151501408124952) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935485086) (lf 954863185017077814) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 136354743648356) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 93469226123296) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880453079184) (lf 123158724870172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 14630469690) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324327) (lf 1130511268676403222) (lf 69826438324327) (lf 69826438324327)) (lf 116557292929052)))) (node (node (node (node (lf 286739) (lf 94567329153068) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026938369496236060) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 963880284305670208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 1130493677161185312) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1008926172627337306) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 11543593004) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 15034024032) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 7084369463003828371480) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 12080627764) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 981902373625217110) (lf 14832853197) (lf 14832853197)) (node (lf 3326257) (lf 10737680404) (lf 3326257) (lf 3326257))) (node (node (lf 1279039888305635340) (lf 10201579544) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620096835744) (lf 1035927978309894198) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 128108474179749) (lf 1130507969201946632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3285391) (lf 114360350015526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 1116992772475125814) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 868380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 116561118134336) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 1130507971080994852) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 125353654730852) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 954862082686664756) (lf 3154468903) (lf 3154468903)) (node (lf 134155184283858) (lf 9150539935839179931724) (lf 134155184283858) (lf 134155184283858)) (node (lf 3211535) (lf 1130534363252768862) (lf 3211535) (lf 3211535))) (node (node (lf 100615985504407) (lf 8043645190834743672856) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 14362329174) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 104458302767124) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 98964502642716) (lf 14966595743) (lf 14966595743)) (node (lf 11953940565911115702276) (lf 105561572507706) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108013067185963174) (lf 1130507969470382092) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3219847) (lf 130853695766576) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 105562445267008) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 105564659515436) (lf 15637815461) (lf 15637815461)) (node (lf 5302214727) (lf 1008911878103760960) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 1130534359494672422) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 954846689523630104) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 963880283500363828) (lf 1450033) (lf 1450033)) (node (lf 135254360342678) (lf 1117004865827848268) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195163) (lf 130851011411976) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 9150503878454858579992) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 7896125297933001785398) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 1117012562812010586) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 7010528444612839030810) (lf 3342663) (lf 3342663))) (node (node (lf 87046200935750735069642768) (lf 109964048203804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 981901273039798330) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960523) (lf 138001863180308) (lf 7449960523) (lf 7449960523)) (node (lf 954846692946640920) (lf 1044939574134489150) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 13490069641) (lf 1008922874092453972) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 981901280421822548) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563640414) (lf 1130525564072607792) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 954862085505450036) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 8412724220483030745172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 114358605185036) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 963853891597418520) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 117659958689846) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 15436071014) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 122056528871456) (lf 3342681) (lf 3342681))) (node (node (lf 2617548835) (lf 136352864600092) (lf 2617548835) (lf 2617548835)) (node (lf 127557309112516) (lf 15033172026) (lf 127557309112516) (lf 127557309112516)) (node (lf 13503584176538449985582) (lf 1130525562327777302) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 126453166161948)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1035947767908483100) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 13423345728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 16845635616) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 1117012563684425818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 11543756844) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 15302459492) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 138002265882694) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 918834384642457654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 11140382740) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 94565113888796) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1116992771602710582) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 1130525561388253192) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359091) (lf 855775193363628070) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 105562444922938) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 136347898544156) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301381) (lf 963875880487796800) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 1130534359360454692) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 1138794) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 12080070708) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 981896877409255500) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 9126969352) (lf 3326223) (lf 3326223))) (node (node (lf 6715326495144419672198) (lf 954873082366558232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629402) (lf 8265006136212335362102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 123159932829786) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506497) (lf 91269531746326) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 1035927976698888220) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 126457259802682) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 1130517865075179532) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408255) (lf 127556100358206) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 117661167050838) (lf 319495) (lf 319495)) (node (lf 127555161342116) (lf 109962706370604) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449731143) (lf 126456722931776) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437736) (lf 1130511270018580522) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214731785) (lf 1026904284635299864) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381430800) (lf 1117002670831239220) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120885333) (lf 1117004866230616140) (lf 8120885333) (lf 8120885333)) (node (lf 3326235) (lf 855760899175251980) (lf 3326235) (lf 3326235))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 96114251527134608856825886) (lf 8486421108292781178934) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709890896033) (lf 1035951066711900256) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293515) (lf 122056126218266) (lf 3293515) (lf 3293515))) (node (node (lf 106113677910169) (lf 1008911876090232860) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 981902372551442490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116976279532273688) (lf 1044957166320730182) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 94569476931722) (lf 963864885371519020) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 1117009269243183188) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018081) (lf 2056262) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 7084360455804573614104) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8412697181293080428596) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1026937270387376212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 8781505939988143390732) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 9150566928849641881624) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 119858981978166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 136347898544234) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 8191210140623480274976) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 1035940071326973980) (lf 11476967587) (lf 11476967587)) (node (lf 127557309112456) (lf 15301640250) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040706222) (lf 1130494776270176282) (lf 16040706222) (lf 16040706222)) (lf 136348502523932)))) (node (node (node (node (lf 1204359) (lf 864791193341919286) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1026943867054456860) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 8265060184905422045248) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 1130514567882424352) (lf 1728691) (lf 1728691))) (node (node (lf 139271) (lf 15033491552) (lf 139271) (lf 139271)) (node (lf 846773498580123788) (lf 8043600170231632674868) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698602707) (lf 1638506) (lf 14698602707) (lf 14698602707)) (node (lf 3326217) (lf 138004682096710) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 963853888912834584) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1008906378532044854) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 9150611998930776129622) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 12751192084) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 109963242799132) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 963875879145439290) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1130485979237498892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 8560289140584953397286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 1105978) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990906280989769868) (lf 8412697187890150195264) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130791) (lf 16845684774) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 1138814) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 7527136372163099492404) (lf 12819243183) (lf 12819243183)) (node (lf 6376054807) (lf 9150593979034708475980) (lf 6376054807) (lf 6376054807)) (node (lf 3326229) (lf 7010456377123196321800) (lf 3326229) (lf 3326229))) (node (node (lf 7896026205551422750854) (lf 13423018008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 125358956118106) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195205) (lf 127553416003606) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 100064014286876) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1008918473160097850) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016103) (lf 137999044263956) (lf 16712016103) (lf 16712016103)) (node (lf 9328361479) (lf 15570108486) (lf 9328361479) (lf 9328361479)))) (node (node (node (lf 1368199) (lf 963882479503720524) (lf 1368199) (lf 1368199)) (node (lf 127555161325704) (lf 918828889097732140) (lf 127555161325704) (lf 127555161325704)) (node (lf 16040730831) (lf 136352327729216) (lf 16040730831) (lf 16040730831)) (node (lf 2056413) (lf 1130525563669954602) (lf 2056413) (lf 2056413))) (node (node (lf 5436088337) (lf 83571339657240) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 112162266251316) (lf 12953460909) (lf 12953460909)) (node (lf 8120885273) (lf 8486466160781729382484) (lf 8120885273) (lf 8120885273)) (node (lf 3490077) (lf 7010456379322219577356) (lf 3490077) (lf 3490077))) (node (node (lf 87971199107208) (lf 9150539907251877609496) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691372703) (lf 8043735279319965663286) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564941984) (lf 15033417824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244369) (lf 7453340374375221149722) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454609) (lf 105561572507676) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 1008926169741606970) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 827469) (lf 1130496975025029142) (lf 827469) (lf 827469)) (lf 100059182235659))) (node (node (node (lf 1155211) (lf 1008923973335646294) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 981879283881033772) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322191048) (lf 117661166813270) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 16443572328) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 7896017195049270280216) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 981883683269722164) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 126458065109076) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 999881586956746772) (lf 3260715) (lf 3260715))) (node (node (lf 119857371897994) (lf 1008889887871205400) (lf 119857371897994) (lf 119857371897994)) (node (lf 141300197744817) (lf 1008906379203444790) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139264549) (lf 1130485978969063432) (lf 57731139264549) (lf 57731139264549)) (node (lf 3277151) (lf 122056797306916) (lf 3277151) (lf 3277151))) (node (node (lf 12013887651) (lf 963886874261880860) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 126452293746746) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1130507970409906202) (lf 974899) (lf 974899)) (lf 954857688062918700))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 14227767324) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 136347898544186) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 1130525562596212762) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 1035945571368353878) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229187940496) (lf 14631370842) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3252619) (lf 1130517868430622782) (lf 3252619) (lf 3252619))) (node (node (lf 945853788618670227) (lf 9150395792063801491480) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134153036538034) (lf 126455917625396) (lf 134153036538034) (lf 134153036538034)) (node (lf 9224371956382669815962) (lf 14228111444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 84667093172244) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 9150620972045170425880) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151776) (lf 1026920779055136822) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 1130496974085505032) (lf 6778560549) (lf 6778560549)) (node (lf 3539297) (lf 107763280150566) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 100064887128118) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 15301640220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448781) (lf 8043735284817523802176) (lf 5436448781) (lf 5436448781)) (node (lf 2007221) (lf 1130496975964553252) (lf 2007221) (lf 2007221))) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 864790088797077556) (lf 3288719399) (lf 3288719399)) (node (lf 5704818709) (lf 7896161338824648720460) (lf 5704818709) (lf 5704818709)) (node (lf 3293453) (lf 1130531063778312272) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 83571339903000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 1116992771199549494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364418591) (lf 14362165334) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522875) (lf 14898937876) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 1026919677798285340) (lf 10805829787) (lf 10805829787)) (node (lf 11953868503918561476612) (lf 105560230330426) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108016365787996386) (lf 1130496974353940492) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473785) (lf 114361021104176) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 963875882433953856) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 94565114003500) (lf 15637815463) (lf 15637815463)) (node (lf 5436465223) (lf 1008911876761583680) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 1130517866820010022) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695919) (lf 83566776254488) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9150449850652492824628) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145746) (lf 126457528238156) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293463) (lf 114358336749576) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768329) (lf 8412634115505134338072) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 109963377459254) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338081) (lf 119855224012890) (lf 6510338081) (lf 6510338081)) (node (lf 3227975) (lf 720660607472500762) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 475164) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 1117004865827602490) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016073) (lf 138000520839188) (lf 16712016073) (lf 16712016073)) (node (lf 810731504870522904) (lf 130856782774366) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1188963496369373188) (lf 963886877818667092) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 112163608674380) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 138000521019440) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 7895981166252251250712) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 1549291054145634328) (lf 119860995244116) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3277089) (lf 7453250294686092181516) (lf 3277089) (lf 3277089))) (node (node (lf 32437539397651) (lf 8486466127796380549144) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144030826654) (lf 8043744286519220420662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 15301853284) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 96767761055776) (lf 3490133) (lf 3490133))) (node (node (lf 8265006124671624741008) (lf 125357748158492) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455598217) (lf 1117012562409111610) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 137998776188950) (lf 69826438324303) (lf 69826438324303)) (lf 116557561364508)))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 117654858416156) (lf 12148121765) (lf 12148121765)) (node (lf 927853687049044106) (lf 981894682815184960) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 1130494776672829472) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 1035947770391609434) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1117015866312949856) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 138001863196740) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 7527091320773662916632) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 1116991672091082804) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 119861129461846) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 855771894291628052) (lf 3375413) (lf 3375413))) (node (node (lf 1279038238836817932) (lf 810742494416699420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 12214681654) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004484) (lf 137997836664840) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3309935) (lf 122056931524646) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 100064887291958) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 136347495776284) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849541) (lf 9150539929242110165056) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147479) (lf 137999715713060) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 15436144742) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 981883680853540916) (lf 4228243499) (lf 4228243499)) (node (lf 134154714497220) (lf 8043744298613848326220) (lf 134154714497220) (lf 134154714497220)) (node (lf 3244303) (lf 1130534363923857512) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576050203) (lf 7822284278442500816950) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 1117010363788755030) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375425) (lf 909831583300042772) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 954863182198259740) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 116561655005242) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365787996326) (lf 1130511268005314572) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3416479) (lf 12751257662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 882795696314450053) (lf 1116998270033264704) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15637717129) (lf 918844286689706028) (lf 15637717129) (lf 15637717129)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284712) (lf 1130500274902138922) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214731789) (lf 963853888912588824) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 981894682009878580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145686) (lf 112158642618444) (lf 135254830145686) (lf 135254830145686)) (node (lf 3244315) (lf 675616911396077580) (lf 3244315) (lf 3244315))) (node (node (lf 2214797333) (lf 918817895323631640) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705591) (lf 8043699250522946633782) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 1026943867457142880) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 7453250302382673575962) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919820304) (lf 918839882200645660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167502018) (lf 14227767354) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960491) (lf 138002668584980) (lf 7449960491) (lf 7449960491)) (node (lf 963853892201398296) (lf 1071961172301365310) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 13490135177) (lf 1026937272333533268) (lf 13490135177) (lf 13490135177)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513262256791076880) (lf 1008922878186094676) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1720444884563640382) (lf 1130534360165761072) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 123159530176596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 127552744914956) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 8265123213309972791320) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441187619047604256) (lf 963870384271835190) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 1117019159881777254) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 127554087092256) (lf 3359067) (lf 3359067))) (node (node (lf 2885984291) (lf 981896874993221660) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 1117015860944044090) (lf 114362699776136) (lf 114362699776136)) (node (lf 13503584176538181550126) (lf 1130534358420930582) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9329000476)))) (node (node (node (node (lf 1335429) (lf 1116991671687872519) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 14630469660) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1117002671636545600) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1130507970812559392) (lf 2056371) (lf 2056371))) (node (node (lf 918828891648401546) (lf 119855828156506) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460010125) (lf 1116987274044571692) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 1117018065336205412) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 138002668585030) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 819738703521300504) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 954863182198292534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 123159664394326) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 855775192826560532) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 11543085084) (lf 4228128799) (lf 4228128799)) (node (lf 5570650179) (lf 109964048203834) (lf 5570650179) (lf 5570650179)) (node (lf 1099005867796758692) (lf 1130531058946473992) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391859) (lf 8560145025396877279270) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 119855827861562) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 7527082324569524437036) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 117660629778496) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 1130496976098770982) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 9329164394) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 1116991671687921716) (lf 7449600047) (lf 7449600047)) (node (lf 6376054867) (lf 8412724216084984234060) (lf 6376054867) (lf 6376054867)) (node (lf 3178773) (lf 74771488473096) (lf 3178773) (lf 3178773))) (node (node (lf 7895918115861830975622) (lf 963880281621315608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814563866) (lf 8412580088802280210486) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708973774) (lf 9150593986731289870426) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522881) (lf 104463671476246) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 100062672109596) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1638458) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659657) (lf 1130525561656688652) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441023) (lf 130854635290686) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 1638535) (lf 581639) (lf 581639)) (node (lf 1044931881714614408) (lf 13423181868) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449862223) (lf 1035933475868033088) (lf 7449862223) (lf 7449862223)) (node (lf 140754200461544) (lf 138000118366250) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3288473609) (lf 1035911484024258584) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381414416) (lf 8265060178308352278580) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5839167513) (lf 8043744303011894837332) (lf 5839167513) (lf 5839167513)) (node (lf 3375389) (lf 76970511728652) (lf 3375389) (lf 3375389))) (node (node (lf 87971199107208) (lf 8412670144302153367576) (lf 87971199107208) (lf 87971199107208)) (node (lf 96114251527134608588390430) (lf 918834386655871030) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345375905) (lf 126458870415456) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342667) (lf 127553684439066) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954585) (lf 1026926274868150300) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167501956) (lf 117654858416186) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 876645) (lf 1130491477466808342) (lf 876645) (lf 876645)) (node (lf 83571944439832) (lf 1071978764487606342) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 221195) (lf 116557293273172) (lf 221195) (lf 221195)) (node (lf 95668988559498) (lf 117659287601196) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556937) (lf 116561655349332) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018049) (lf 16845979722) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 900818891721572376) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8486484157588052852788) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 125358553464916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 693636807732150292) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 981868290106933272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 9150566945342316298294) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 16644030584) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 91270471270436) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 112157300195356) (lf 12013838499) (lf 12013838499)) (node (lf 1044949476249731208) (lf 125352782102586) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407076245678) (lf 1130496975293464602) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959388)))) (node (node (node (node (lf 1335431) (lf 954863185889493046) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1035951066443415580) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 8412634137495366893632) (lf 5167996997) (lf 5167996997)) (node (lf 9224480056518695862450) (lf 1130517866417356832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 15033524320) (lf 253969) (lf 253969)) (node (lf 846771849111306380) (lf 8264961099116549947444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134467) (lf 13422805098) (lf 14430134467) (lf 14430134467)) (node (lf 3178765) (lf 1130517869235929162) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 981868287690752024) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 1026920777309962294) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1026938371241181270) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 13153894420) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 918833285130780700) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 981890277923356730) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1130488178260787212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375481) (lf 8781650069469870669862) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 1138746) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 819749697295401004) (lf 11879637157) (lf 11879637157)) (node (lf 990904631520952460) (lf 119859653066816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130775) (lf 1130507971215212582) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433735) (lf 136348502573176) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 7822284277342989189172) (lf 16040468655) (lf 16040468655)) (node (lf 7986667591) (lf 1026932872340865100) (lf 7986667591) (lf 7986667591)) (node (lf 3162391) (lf 87970057289736) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 1117002668952191000) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9150449851752004452406) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926440472734) (lf 1035947768177016922) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 855766397270605846) (lf 3227973) (lf 3227973))) (node (node (lf 53328528793625) (lf 112155286781980) (lf 53328528793625) (lf 53328528793625)) (node (lf 112713432342661) (lf 1026932871938015290) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257865) (lf 137999446966292) (lf 15638257865) (lf 15638257865)) (node (lf 105562444922887) (lf 15972810822) (lf 105562444922887) (lf 105562444922887)))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 12885934144) (lf 14966972619) (lf 14966972619)) (node (lf 2056381) (lf 1130531061228175402) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 6641602569237720039448) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9150503893848021368884) (lf 11879686289) (lf 11879686289)) (node (lf 8120967253) (lf 117661971955796) (lf 8120967253) (lf 8120967253)) (node (lf 3522845) (lf 693631313126834188) (lf 3522845) (lf 3522845))) (node (node (lf 10738671752) (lf 954846692342661144) (lf 10738671752) (lf 10738671752)) (node (lf 864796144030826654) (lf 954863183674900534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9445746397716005126304) (lf 1117015861346893920) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293521) (lf 8191210137324945391642) (lf 3293521) (lf 3293521))) (node (node (lf 864779649745617040) (lf 116561655005212) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027736550504384708614) (lf 1026940568519524410) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827437) (lf 1130500273559961622) (lf 827437) (lf 827437)) (lf 100064886702108))) (node (node (node (lf 1269899) (lf 1008923970718318603) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 119858310889516) (lf 3288703019) (lf 3288703019)) (node (lf 8265082710607389065360) (lf 14362935382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 16846274670) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 8043591147639215128600) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 123157382692916) (lf 169328347856916) (lf 169328347856916)) (node (lf 120410684874907) (lf 9150621005030519259220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309867) (lf 1044917583901540372) (lf 3309867) (lf 3309867))) (node (node (lf 119857170497674) (lf 125354526933016) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115557105825) (lf 123157516910646) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806309) (lf 1130488177992351752) (lf 6778806309) (lf 6778806309)) (node (lf 3318163) (lf 127554355527716) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 981901273039798300) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 868410) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130511268944838682) (lf 811059) (lf 811059)) (lf 981879286095626284))))))
set_option maxRecDepth 524288 in
private def p33583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a32401ce7f21ca1e2c85282c700ba43bc0d5836506d20c7c11b8e631b560dac32c827d21d2110c22584571006032407881dd0a7a3a92401c80d100a179440150f18bca2a52877c2c70cbe196c1c6836106ca0c7c0dc8e63056201e46d5827d01a239ec6f0845700a643b605590eb8d5619fc38182d0a1d301e413e80d121a9439e22a8e98a1cb1e2c852907f1ca1438e3618120a1c3196422584571cb63fb472e50df81ea03ec8488df6a1bb01840018120a0cb1a84382c7ad0e0938260418459019129065928a4104c62e3a3c5d065058e01f485a8e7f0cbe196c3c58191037206d40d881ab071a0d8418682411bc2382473150dba17a02aa704d0d11c11365e6cb80aaa19f1e7436150cd8986378285ec6c3216f1e743574e099b16014c15580d71c2a37ec85e814701f6365e358901702411e2e163906320ca01f485a805d1cfe197c32d836506d203241b5838d063e41ec85b82790f151c2e346870a8f17110c32c8d97013e029486690cf059e1c0c33f878b21b6117c704819b1bd217545ff816d1a8938267018e010baa17ac121859d1c11436e86c8e070346375286cc19b033e37b26cbcd971cc5435e00383dc9b2f434422190d501ae19641208243046e35fc6c790cb1b2e11647ff859d1a814356155907100a6434e02b8de6a1a301dc03c8df6a197037c06b8d92a16f07cc024807d0cbe185c30a86130c0e025418381070442404c12183b70b1d4196163807d216a017473f865f0c2e185414c9065216e0d941b4836b063e418c064907b020e432c7288de11cc637ec158819b00ee110c03e86150c26014c83880df01ae39e46c5804308b2025480984370745433e6fc819b1bbd43366fb819b1bb9432e73190c99c5609ec72850c78f561afa85bd0b71c5543160c18dc0a16f42dc73150c380a600cc06a90c1828e42ee030906f815641bc34950b79cfe0b1c03e90b51ca207bc0d581b1036a06e40c880c50cbe0a6413d90bb00fa196404e80db01be42dc70f90831c3942fe2618126a1770ac403c90bb0e0619fc35590bd9bc239ec0298457015542ee15882d0a1731e3436850b7856201e432c84510baa29f413486f90d061ab405580db1be213bc7105065802e197c163807d216a0a6411790650121418e32f865b0162038c83150b583f609da859c59907c5408681082cea1630af416e8364a15f0a9c02a80ab20e21abc1b5868706c21bc41868224a15b41d483ec36b061a0d82836c65920da41c4754906920f942ae1679021044942a63d586eca14f1eb436650a58cbe0a74150808105864282851c2a1214307d413b4ff5882e1964218842d1d3a3a4c7548057088e0e4484e8ead08be14f42a08543096a3fd284fc7ab0e8542762238057033e02ac35586af0cfe1a1c3ac874708d2145c1ed509b8d9a1eb4356509983560af41bd8364a12f1b840e6509381f6014c84950678c2e182c02d805d0652419a84ac67f0d260182849c6ab0d5a1abc33f86830d0e1b8436686c3039a05cc28b8122a12306c4830508f80920242846c22521171b143c686f2a113048403086bf0f561a4a843c6e3210b1eb435c507f810241fa841c42d082140460419010a1031bd4055868d0d65060632c8180a0ff0b0c139507d9fda3ab283dc65920f301fc0be507780fe060283ac1f1044941ce32c817c830303f40c05071859e02ac381906f8f561aaa836c0df059e1c0c33f86ab0156111c74e506b8306374a834c4531d39419e05e80bf06d1419605880b306d1418e1c68364a0c319641b1c07f03010d861b180c306c1417e16585f9018a0d9282ec6250776144c2555043a0861c7a329c6250ca5416e19a860109e541660978328a0af05ac0c550558c5619c2829c2ff20a31e84388c7af0e21413e31382ef060d40e63209038a09b180417f504b891a13ca824c6370ce1411e1b983170e331cbc389c7b30e311a4638983730d221cca822c7b120871ecc387504185ca0bfa81fc06f07e940f608f8316a07718fc81cc677206f188432947998f32180a3b2c7a50ec91dbe3b787b30dad40d63d9876ea0671a4438e8316a0631b6c249c7a50e2509be161826e890f123424983a700261cec3d5867c88fb11f405a8486a05f188c2c7502d8c6e0d3418a502b83ea0a3413750278cc2199c2879026a05319843338511204f078c0f081ab0709409666885b5198d195e33a8656a0470b44810c6ed203f1eac381501d867a19a280dc0b5018a078280cc749202f1e343625015835a14f2809c0bb018200aa0fbc1f703f2187a808c45f0829403e07481a902aa077a806c4630191402e288843ca013183430c84caa00f116c0d68538a00b19dc32b50038c7a1952800c0e9035205540f04fff89d63fb47f447798f561de27fec511088107a605780bd03c9078e0f480b103c53fee31086569ff3154c22d84849fef03bc1714ff587b63fce23487431fe31eac3ac4fef857e17da267c4cf0c1e13222abc65b0cba158a2a8c5570aaa19a22a7c5510a9e19a27f4cd9109de365229dc08307363fa229bc53b018a14da7f6c1ad0aa6116c29e4feb80b203b41f380709fd310ac22c840c9fcf07ec137447b8a2219a223ac47508f603227f2c7b30f6105ee082817a9fc73f8c67784d51a2d3f8e26c84df19bd3f8624c849b00553f7e176834506653f760fd82c104793f6e60684d91821) (ReplayFast.packedGroup 6 0x44e46d3514d828e0182857c081058609cc13b827903d642ba8a4c6590822451c20b802f0115447e02a9075223e08aa89bc0ab225742dc83a51238f3a1bc287dc28504fa389a87ac6e521d31e7434b50918baa3912343c053015642f409344ab8f1639fc73184ab22461a1c7228e4308aa376c029912b0556185c305832921ea0d840d5913306d60b0c89b8e3700f219fe05586ab0cfe1c0c16a4687895639fc73182ab0f16196430b860b00aa0ca487a8361226602e406382c322921054013838f21221a1c6f38ddd08aa168c87e90fb0de91a1e868836b00aa0aac7288e751bf607c422a85a30336089c87486f11b561a1c7ff86af1cf2452e06f80aaa293448c73b504385fa410c19a471f8f661c7a74dc59f0b463a6a8a3c659010610446d8842d1d2d451622a8e42a287036c06b8d80a15b09fc134468383e2015413486f70df219fc34187030dde42b4167514185fa44fe828864ca27b06c483d513b832a066c6f847058df21c141685123895637843c584ab21ea44cc161860b035639fc32c86151ca2175483d8dfb22463fb473d84ef2253132c25e8d0ca24739fc3c584ab21ea44cc1618e510baa44a4228807b1cc60aac73c80df224544e613d8da2a26f066c83d8df4a0a7414c326513581b643b2899c6170c1606ac194836889571e2c73f84ab1cea44c62d18e3ca25f39142d18e94a0cb4194046512d8f5a1a82895c0df01a2391c7ff8da4a2531e2c71e512383e2015432c8d4517fe448c0b6867f01561c0c35782d50d0e0dac3788361061a41d2893cdf5224b168c70051238d561bdc055816d04d9447e2d18e56a21b01e402a81f121fa09a437790ff8f5a1be285bd0b70de120367128049101943ae02a90fca10701f4406c0e7012112ae73184ab04fe203425580790f16442430586130b6206d40c08e7f1cc60aac8418df503e243f437686ef0cfe1a0c38186f904d217547018fff1c0a037c88650838f16182c30985b10d19203685284ab0f16182c30985b1036a06047318e7f101a09f43468d9e89571e2c8848e7f1cc60aac25590eb1c6e395c6c3845501ae43fc8418da6a233064c0c280ab0116444635587ab0d3d43fe255911ea1d70204161827322324292255c4ab036a016c32f865b21d60204161827304ee0d94852801701c201c40aa838ca1d71e2c30586130b6206d40c0868d1bed28a603e804301211a3632c8a2889571e2c30586130b6206d40c086590956429483f868d1bee28a66a08bfb02d628a2841c02f0b1e01941138693002219fc3a183dc8d1b06d40c084ab214a1e2c30586130b6239fc73182ab0d1a420c87590ff04fa2a2a87fd1091b4a36c46bc90fd08aa163a875c06f2221420e32c80db01a236847f690fe8d1b43ac06f80d11b6912ae3c5860b0c2616c40da81811cc639fc255911921a2447c34690cb21d51a363468fff88b2420a346c2ab0cb2448434680db01ae36046bf8d911ffe175469f512188a2115474a468da21219643468e431c023a5487e85d50de22fe469f868702da446a346d12121fa1bd42c7868d1b221d2c87c51218cb237d472285d5072a2fe469f83dd02da1a3e3a680ab0d1e1ad22c7c6ed0dea19fc34686930e96163a88fc78b223201f4884860b0c2616c40da81811cfe398c1558e371cae361c22a80d72226039c88f80c7210639641ca83dd0e861d2c33f868d0d261bd40328005044d447e0da81811bee434402d836901920c3422d822b1cba1bc40cf911d8d0e446e35780aaa23301f41618273051e094a889d0cb055619648688df71cae361c22a8d4117f605b486bc0ab0d561abc33f86870d261d1c2c7d0d700c912ae3c5860b0c2616c40da81811cfe398c037858f222212ac889511781560f7435791158f3a1d1a889c07d04aa3944161910f851e09ca255c06f130a197430a860707d2171c255910ea223182c30985b10cba196c30a860721d60fac1f384ab0c9e2614887ccfd09c635aa880c6f50efe1d2a875d1090c16184c2d882ab220243ac87e86ed0cfe1c0c886cd6917f6098c16850eb80f20aac7238df51c92112c0cf8d6917f602ac13190eaa2171c2c168510980aa015c721510180f20aac32c9101089635a46a08bfb04c60b44381867f0d561bb405590fd02da37d2880c6591c8e3a5c87e84552215163e070807d0f16182c30985b1036a39fc73182ab0cb2027405180db01be163c88091091c8e3a5c87e910b8dea1a343a583dd07c20e5425a8e9f08be1502884c65908b63fb48418e1d220f17546b45101836a016c32c910108b63fb406482c31c2144060da805b1cb6391c74b82c306d20324186845f04563a7c37a839521f71a343a583dc8b1f037c04e807d055643fc88090fb0b1e396c72382c3220b089c881c1eb04ed163e0378043036a016c32f86170c2a184c305860707d60f9c2c784c7027604dc1868025045609541838e37051e0882880c07d1cba3a94161827307d60a3c12a50ff9cf6027415590fb1c7a43f60f88226a1f7028c04e86f50d1a1d2c73a84bb07c143e61ca83dca10701f432c9082a1ef098c5fd50f58cbe196c30b860b06520e341b050f3872a130c1f150f18b460f72877c055044a41d40f58e4f058609da872c4551ccd200e2ea839509de10220c0c07f03011e2e73f82c70f164294872880303220da411b8e631b5609f4406ca8b21e2)) (q (ReplayFast.packedGroup 6 0x8aa8e3c1a7018a030c33591c58bea388a8e1c8330362069c0c880b700a219648b58e1701aa051c8d8c0610d261eac35f91b0a38319645bc834b163546fe36291b8a37b02ac1ab86b10f1a1caa8ddce11050e38328dcc191016e014432c81472363048407a817e906746c40b0817d034e06c40c080510cbe196c6eb8de301aa0acc8dc8389235a0db48398833069e2142839c181034e375c0d88de306da06cc6f691b50322030c83882790dda377413190731759425684a86aaa37306040d98ded236a06c46f182b3034e375c06a819100a2030c8db80ab0d561eac3498dbb0062053403051b780f201d46ee919b1b3946d62298de6a363069c0d88051062245ac70b80d5028e018434987ab0d7e46c28d9c277004a05fa8d8c1b1034e385c0a381b31d1206440288dcb01ee048c2618e82a35f113c05551ad9cca0c446ef51ab857a29028d4d0cf0d9d469e3bf86fea34b38a47278081214146868d08e0a850f07d414351a38e8e0f6a8d0c32f1cc11cfe3ce873ea33f0ae471b519d8e5a1d328cdc07d051609ca8a2c443228a39348ccc2bf0be9444688880aaa32f1ab4055509b865e02ac84d81709fe302ac2378ff10d55465606a916d1c1d464e727832f1cc9464604081faa31f06148478daa850f02041438274a2df050c8b7518da1ea072a6e0c051019a46326cdc02f006237046cd908f1b8d46360448063231743a4351518981f604828c3c32f04cd461615e8364a30701e4133518186960dc28bfc2b904ed45f63da87218f5e1c828bdc05101aa06540e58121219e1b9237ec78d0df945be0a68dd6a26b1d84354c72d0d51437e37f86a78efe1a9a847c07d01ca0a4c84750cb8f461cca0fdc1fb058209da85ac6ff00261dfc3455073830203140d985f520c737b43358dee972300540bf4a3f947e375c0a98d7c947f052c0a48d80900b18ac32647718f5e1dc23d1c7a50f451d8e35980aa8d071ebc3b1426185ce0bfa0bec65904c228fc34188051bf606045c88e651bc6014c0be8e1701b6065483980c3018a06cc74490631ca609dc85a80291c7e10541538e8500f6113c8765063a0c642962fa8e8ca0c7115c8315073900a41ca831c2a500f244d20bec8050cb205f282fc2771ca52e460c088050cbe196432d905f20c645bc5c850638c2e182c193505f8c2e182c80fc32716770dac59d917b1801316e37b901f059d2e4659d8ba6900b197c040807d053a2012548c05520ea08948818df68d0728fc8b484ab0d06453c1b24683947e098486f8df920be37d415380552196429403e84ab22d2197c32d836b20ce418c1c681ab06d20324186846108ba380c702807b01be1a0c1678df70e0e09dc3ce81eb0de2089251fc261147e45a46fd81b115220d9251fcbff147e37f48be834b1ae52cee59d8345069e316a59dcb9106962cea8becc5915230b745464a3f83022ffc30b860b064e45f416e8a9122fe28fa8bec6170c160c9c5ff917d1676316c8bfc34f1ce145f630b860b064e2ffc738834b068a2e428bdc34d164509861308bfea2f343f48b8c5990be144f60da8328a1bf437c7314261a27a09821a8c6350a3a19c2130d17106a237f413c86ed04c2394a8bbc2e705f945c61a88dfb061a45c47385175a28e3a128b9ce8508a23a32376c07f0dd945c68b48a4183620da21a8d17106a11bb613a8273004a030c830435194820d0c13c865f0c2e182c32d86ed06960d4403f8181064e2cec1c282db04e639421a8c2791bee0d4404087548ddb29041a18279116e1bb40c08df706a21d560f5827486a309e432c8df7010209d41398017005207d40fd80b3018e0a8c15c82c5082a37cc6fa8df91c16380c1428055044a01ec2288d9f0dea02543bf84170d661d5420283931bfe10dc70280df01560d446b94a419bf629048b8c34f1ae529061a18a40a2df0e240bec1a702f929060c082790c2e182c1938a408ddb185c30583271721098613086ed227a45ba0dfc0dd015606fc234516f84f236348b791511b5945be140827d1c5a092c73246eda27a37f43768e1722db069c83d46ed8302378c06a81470dd906060d781808ddb45ac028827900c21a4c3d586ed20ea38fc8b68dad050209f4716823f1cc945b603f865902fa05fc0588015012145ae0188dcaa27b44f46fd51698596459e15e84aaa1bf06c40c086170c160b3425582cb06d2437c194516585da0d3c19a51638596458622e85f48f631ecc3d890548d731ae43d68694a2bf37dc2ea8e029fd33fa46bf515d88c617d28aac0fb0d0d432e166865f0cb612ac16590cb06c20da40d5838ca19741fc82f82cd09560b2c83386170c160c3419481b506ca0dac0c090d122b244248aa80cb0146034406f915d0bea02ec230845d08c6432c7238db51c0a3a9474f8e9720ea010c04a839509de1bd420b877f0eaa100a8aecda71cb601f48adc45d0191456615282a71c6d45560c082cf0e0e1e74378910921a2455411591578b3217ca8aad1091bea17d4221846320e2067c724505f859a12ac165865f0cb6417c1c681ab06d2437e11b85f2a17f014c72e8e5721be068c85f505f86c208dc82f515388a6390a8a8c0e1145136f68a88dbd1b36060c6cf4dbd831206146de51519b7e37c40c38da0a29f03142fa504385ce410a89dd13b1baa064c6eb5139832238440c981951bee06046ee50fba1f6) (ReplayFast.packedGroup 6 0x37ec73d80fb212638ac84486930f561afc25e8122a12700246fd8077028e03540c880c5016e0144143918f1ca2072c84982ad0dce02ac3c68449089e114c35291491ced422602890c28d2f20cc0a380d500120644028869722d645348448dfd1cca03ec8c4917b0d7e06143d58dad0d26018c84780331c5942260c8869722d6051c06a82b3211145ae34b80091066051c6fa80fb212a45ea1a9c32f06a51a5e41986971c79438e07d807722d605c234bc009062237f403b80d5023a064405880b700a21a5c74391cf005a00bc01980351b5a38b474080910126423c13c8431235a3a14153844520e120ce0a380d5023a00240c880b1016e01441b58833061a0d8487183111bfa01dc34b8e87239e00b40178033006a36b47168e810126423c21891ad1d0a0a9c222906f00d1473e0048dfd01f606f408e81bb028e03540c880510cba196432d80630d261eac35f8123096a158c29b4697801237f407d81bd023a06ec0a380d50322014432c91b900c61a4c3d586bf024612d429b85430d2d46e605880b7005a00bc01a8dad23623a0234bc0091bfa03540c8805100c61a5c3ce86e51b96073282fc0c3016e07ac0f8905e9b97060c6e551b1886e024a8b7c0d500a201a28b5c6590d9e1b343ce87ad0d861b8c0919153839a451625a85430a6d438e1b58833061a0d8471f8345069a00246fa89cb212b060c6e14833828e0354004819100a21a6c6fa807723121afc36287ab0f1a1a4c35888330156425471290c38066018284ac0d5016202dc0288061005a00bc6d2908f012238e4147915890ff00bc8614833a2a639240dc8e3f06da451471c469b828e03540048191229a20cc6fc869b1be60a1c43f8df68d37051c06a800903220314061805103da422434d82b50efe382c37a90e2906706448a68833028e035402891890d7e1eac34990951b5200bc030514d828e03541539088a12b01440a3819123121b143c686f30d7e1eac34980d5018a030c84a908900c20ad400280332176438e11490db8b3217e2861c185011142ee73082871c6942560a3819101aa21fe1569088906701440a381911066462435f87ab0d261b143c686f3028e03540c880c5018601448448061054e0ab415a800500664694114919b0b3217e47304833828e035400481910186422415382ad1bf2466c6fb4009818602dc32c81b3001220cc85d8e48906720cc0d381b3030203140619191237221fc8a6909490ff1974305865b0c2a01e403a807b1c22369c72c8e571ffe130c268855f1cb6152443f5095a322430c41981a70362064402890db1ca6384406a814722d602ac35790950f3a000c871516ba322031406182b70bea398284ac833034e4644708814701aa425286dc833034e06048b791cf218620cc0d8819100a246c4001916b02420abc86d51b1a39e430c4198191016e014432c91b0a39f03348e751d3855e0a94732509580a242528e7c16102fa069c06280c301aa036470f8da11ffe473c70e51b9a322430c41981a7036606c40c880511d12388472e80d500f20abc8e980ab0d5e1e7436191b8a3a706cc06280c31d3211548e6c5f51d59430e0d990c31cf546d675691958baa3a82861c009018602dc32c90c3217742ec8d98e36a17700248da91531066069c7078147036238fc8ca819100a201e415790baa36b00c46e150c3818a030c861914d88ae17d483450c39066069c0d8805121861d0c3d58693236a00cc8e6914d1c2d47368da803321861d0c3d58693232220cc0d38051239a38448a6c0d52299474615b8e60a39b430c3a3879d0d5e069c0c880792399473e2ea91c4a36b430c3a3879d0d5e46440d381b1032239448da8079239a38b28dac30d018602f40f9823d048646d28e6c051055e385406a80aaa36b031406186130c1617d42d350c3861a20cc06280c3017a02dc0288659236a430c8e481f3047a39dc2cc84151cea472e1c783dca393031405b80510cb238c420a8e2f23870e3c8dfc4c307b5430e419805103620c348da90b32322430c72850b3818a030c05e80b70cb23a1420a8e8300520e3c26190b30479430e03c8833034e064415790c31c2946de2618bdaa36b46440b0817d236a175472851b5861a20cc02891b5236e16648798e74a36f031406180bd047a17e40f98e34a36b01ec8c88833034e06c40c880c5018646dc2fc807b232201442cc90f31d06386c8da8e56a36f3a347118e61236b0abc86148338302378240dc54908dd00260d381b3036206040c880c300a220cc0048dd71bc637b406a82b3236a206c8db80ab0d5e1e7437880c3016e41d411291031bb9206e0c081b10012378c15981a71bae035441986170c16088c196816102fa014432f865b0712377c1b6881b20e500260d3805f001246fc06a91431c2546fe41981a7030206448e182b3211245be8b781471b7d437606180b720ea08948818e10a113014434d877f0dea089400680052111002641981a70366064406180b700a2470c15991bf001238840a3869b0efe1bd483a82252206397234dc0510d361b1c86e51bfa3860acc41981a70322030c02880d5019a36848cd8dbf1c22050c07b907521160482004d1c3056620cc0c880c5018601448df878d0d621bcc112822b0012166405585f9238f115c83451bfa38620cc0c081b10c2e182c111832d237e471c5c950b7a16e))) (q (q (ReplayFast.packedGroup 6 0x105474c838f21e1101e0048e0700ee064406280c3016e014432c8277005207ac20a8ea108a214942d18e9882731a9c18781a9036a0644028865f0cb2196c22b81390712101c428807701561abc3ce87471c4e19fc7078e3f1c8a38e4335887e8cff19fc32d865f036a06a41c480c3016e19640f581ed20be09dc8d2866b1c22396443fc36d09de310a33fc4570322014403b80ab0d5e1e7437886ab0f561c0c32d865f036a06a41c48225061a37e4335887f0cfe387427786be9bf3030c05b8e531cca09cc13c82d090ff19ac33f836d10fe1afa33fc07708ae1964621867f10ff13bc73448518cb6197c18781b503520e2422b8009032237d46fe8df11bf219ac1b688510cfd101e18781b5035204e422b8009032201e42038df51bfa37c46fc836d0cfd04e622b86a70012064406280b700a2196409c817d1bea21fc868915f0156105435791271c020e3c3ce90938e8e0f7243fc0090322030c05b805104ee466c0f58d9f00ea4494292413988ae1a9c18781a9036a064406180bd016e014403b80ab0d561abc35887ab0f3a1e3434987470de21df42038e2710fe383c70b8e1d1c2246ec33584ef04ee4224296802521ba04fc25a830d027121fe22b86a70322014403b80ab0d5e1e743a384071c4e1ac43c6877d0d561eac34f830f036a030c05b914d0cd6424c2778e5904e6466c13c887f1b65453603b80c3016e394c139919b04f221fc6d650938322151c295506d8b9a1022720c6591ca6396433584ef1a85389e06280c3016e014432c841500520e3c13b8e3721e2395a203c4570d4e0644028807701561abc3ce86f10e8e1ab43d687510df21aac3d5869f061e06a40da80c5016e1964309860b080e104420a85b1082e0e3c713839b08ce3ffc8368e41212636c40c291489c8301dc7208da5006a0614045509380a242062d190fca0db01448364e27816e031432c830f036a06a422b819100a201dc05586ad0f5a1be43a88407082a0e3c357879d0e8e389c836ce0f21e2386a713c357061e06a432d865d0abe02dc32c80c5036a115c0c8805100ee02ac35687ad0df21d44358878d0e56101c20884170d561eac3ac869f1c4e19ac197835517fa2fc40e385492292168c7234e279d0e1524234440780ee115c5b88e3f20be3a1427785d5080d2dc6335832f0b9e300234bc6590d2e385a379c5d517c51a9e18781a9036a0d5c00480c30cb2035406b80cd01b237c470b8e211c46384c6d08e1f23363ffc70886979c3a0cbc2ea84ef17c514968408226861f0c3c6f0440784d217842034357861e06dc6f0430f8c2e182c08e86971c7a0c3c353834306220cb48dc86f30a4a03348368343023a00240dd8e7b01f60c4415980c3016e0144849832f06ae08940f581ed04ee4694713908f1b4d0d5e0c886590dea1bc43bf879d0d8e1ca409383570a3a147c34d81d916e1149618891b901f601dc159819100a2463c73d914d03da089437a86f10efe1e7435986c70e5202ac093852506ad463e0c88311056646e403b80c5018601440d690dd0dea1dfc35980ab238a2ca622a8e1a8de71a5c71e830f0d4e0c4408e86170c160d0c19691b900a2035c41986f320da2ca4756506d8622463c8dc4b2980ee0acc8368e5d065e2ca48e68b22a0db064406280c3016e196413b8273005209e420a907108a23a82379c05105660c4406b8833237201dc0048191018602dc379909320da19ac22b91bca0db41b48d0827904e546e615980090322031406180b721862a44378879d0e520d5c33585f51c1545360619093065e469472882871c55424e32c909316351a9e3538e70a14b1754729467f856a014406b867e9067031406185f48d4f030c08e8697226638521cbc2771c210dbe2f184aa861f1a5c08e800901861a9c189830f1bfa44cc6f84313835a06e470b430f8186047434b86a710660dac71e80c5229a429482f8077032203140618051061e3a1c06c844901561abc3ce86f1072e089a187d1c106260c3c82f80fb00a246e411386f50efe1d2c8e78e85089e0dba8e7c0c5016e196420a8e83071e130c22983e2a373031406183978b3217e474685a31d050dbe03b819100a21acc34580ab01ae46e41b780130e620e5c1cc87978f5e1e5c30151c1a0be064402891c1044a1bd43bf91cea383031406190a5856a42928a6ce3d0d2e047406280c322660d8418686f3056a4712379c051023a064402f86f290673a248998e208d4f38f434b811d0012014430b860b06860acc188832d23822cec41990c300ee463c3538e6d01ae47348a68b28a39b064406280c323aa08ac37a877f0d6602ac2f391cca3ab031406191d68d4f0c441598191018a030c02886a7165247543bf86f50456475e2cc85e50bf23ab28eac051239f1b1c0a591888d4f01dc15980c3016e0144197816b1cba09dc139919b03d609e46db8225019a00bc04486a70de9463e18882b3023a0644028805f035a1bce51f86f3231145ae0f8832f04f2099a379c6c50f1a1bcc86e50c39c0e06b46f848338622470408e860b0c2a1454861834b1065430e25e8515023a182c30a90c2a29b05ac4de50c389962dba849c515023a182c30a8b291067147c2658b188d7f19648e08345069a2fa234dc6591666310c1a78b9e8d2f20cc34b8e3d0cb61a6c18683610cbe06f41c681b9028e0354004819100a2) (ReplayFast.packedGroup 6 0x6b40d488331b5e47141978009027246448689175032201448dd80ab0d5a1eb43a886f90d9a0e8c0f5826d236a0cbc0ba91cd072a286a1d1c1ad035220cc6d791c5065e0e8c0048139232243448ba819100a246ec05586ad0f5a1b3405e80b7005603d40bb89cb239a13bc50dc66b1d45272e4198daf238a0cbc0c8800902724644868917500a246ec05586ad0f5a1b3405e83a3016e00ac07a817113961d4437c91cf1d4236dc1ca91d0874720cc6d791c5001204e48c890d122ea064402891bb01561ab43d687510df21b34309861500320e3c1d18a1b065e05d48e791b9035a435a8dcc32f001204e48c890d10322014405586ad0f5a1d4437c91b9036e435e86b8ea0a3730cbc0048139232243440c8805101561ab43d687510df20d0c0dd91b921ae37a28dcc32f001204e48c890d10322014405586ad0f5a1d4437c86cd01f605c44e591b91b4238748e8c5d504d6021c20251b9832201440a391b8a39f06440288ead035a06dc7118def028e272c8dc4175865e196430586150a2a05d40d484d1239a19ac6f78ea3098613bc5ea51cd8c2a145430584d10cb22fa45ed84ef2397130c6f451c582724644004915f82fa457c7054175868606440ba89cb238a061434b8e22a38b36cc6dc84ef2363175420449cb816202dc8d84175865e05d42778ea30cd6272a50dc6131b5e18541d18019001204e48c890d122ea06440288833237602ac358878d0efa1abc3ce86c30d561eac37080b1016e39846fb8e59238646c450d50e3801204e48c88df7032201448714a1b8272464470880091bee06440288da7030a286c72e90e3836e37740a3918921c60d140e54a1b8cb219ac2778a1aa38706440d481ad1bba3974261866b09de14b28ddc2af23a136be8ba8833001204e48c890d10322031405b80510cb210442158fff082e36bc7308e55056e46de8e080aa9b5f45d4419800902724644868819100a20abc05591bb23823a4c6ff8daf0cd60cbc01791b7223206a470c51b78a2a182c30a84d1236e37928e0c6ab0f561a4c02891bca377002409c919121a245d40c88051055e02ac35587ab0d2646ec0d68e91237b00d403251bb801204e48c890d122ea064402882af01561aac3d5869f237638646d080351b7a022a8ddc2af22ea002409c919121a201448dd81b71c0e3a448de8db6a3770abc1a19175001204e48c890d100a206ec8dd8de51b3a37548dec035223146ee0048139232243448ba819100a20abc05586ab0f561a4c0a391b91bfe00d403151b9865e438c0c28daaa2eb20cc22a8e7ea29b051c8715127882a39627f8c5491fe1439e1898e8903563882870d0e90eb9435e2ea90d584d6178420250ad855e0cbc007801102ee1004136435586aa398a834c4c30cd62f6a1aac0c5018617d41aa4b2980a2435a1aad0e7001204e48c890d1032201443c586a7215a41a409c91910f161a9c873800921a20644028865f0cb639fc59480ab06aa1abc6f88e1107121e741978bad174e1d1c2ea917486ab06b473f83550cd639ea1aac00902724644868878b0d4e064402880ab0d621e34395906906aa06a473f8e51001204e48c890d103220cbc0be826321a941a609c91910f161a9c873800921a2064406280b700a2196489390e11c16388c8d081a9035a37bc75680fb20d202ac35686af0f5a1e74366874702ee13bc751841523863a72870c051001204e4873878b23221a9c893914d0b9e43828bacb29018a02dc02886590cd617948ba81ad1c3a10548e58e1aa2eb031405b80510cb23a8420a91cb1d312ca6594845722e9438686881910c1618547088df721c206a40d680ab1bba397435780fb0cd61e743618e5709861344093834517b54536868819102fa2cec186914d1c2243840d481ad1bba397407d8687231f130c72b514d83220cbc600866b229a1be43d686ad01562ca48bac455035a3a628a6c27f04d5449e8c890d1032242b61898e171bfa3a347298e8903520c3c6f180ab01f61ab43d686f90ea242cc2ea84ef0812004485650b383220c3c05586af0f3a1d1c859830d1d0644862618686a1cf196c32f81bd0272031406185f50f160e248c880090cb2439c8908c5f187e2ea462c82631cc237dc729866b02de05ac1a78e5d036e3774892c14722f544861b68e70a1cf04e48c880c5018617d43c586a70cb6197c0de838900120644028912106da439c6fe8085030a0a744cb5121a1a241c462f8ba918b2179c8d08e8ca1cf03141b68e8d21ce112c228845522e9439e0048139232243440c8805121d941ae0a39188a0bf448474e844d1d45389e74481b71bc537e635580aa90ff3ffc7424851800a0192353d1d30552394a09cc0c5018617d409c467f83e214921cbc0c3016e07ac0f88396880f0cbc5ee430f88a63a0a09cc30f036a04e41abc357056a0adc71f43579c9a0acc74641398d4e0c3c0d481b506ae00240c880c3016e014409c8e0b1c463a34756906900ee02ac35587ab0d26101c730827703ea38d40a99088880f002470580770322014483480ab0d5a1eb436680c5016e1964197906b02e205d4007800309de3a8c2088e9d082e44646dc8fff213a3aa209cc6a7061e06d41ab8009027239247448e07080e397419790e7080e39740f880091c0e01dc0c880c5016e014432c80ab0d5a1abc3d6879d0df21d1c13685d51d42)) (q (ReplayFast.packedGroup 6 0x185470c81ad0c1606a426881ab02ce036406680d7027246447138e8110fe0cbc8348de509de028473650699d2241a4831cdb71ffe3a92748cdb91ffe3aa26f2cea31d4219ac8e640a1827246440b380cd01b238640d68e27035621fc19781a91d0203ec41980a1001243441ca84ef1d5a17546f2823f1c6521fe7448e871b5a13bc43f4e818d2e36747ff8dea9c4f39746d38e5b09de3ffc72c4e1982ce035470a4de580a200cc0f790b504d936ee6f78e8d01f636be19781769b373a7470d905f089606148a34a1ba3223942401c6b50155059e0b38e748d8b175485690d48d2f37b42778de887470e8c1578e828747464472b43138f3a1a120ddd1bb1b5d059e0048139232243440c88051106645d40b38e0b1bee286c15880aa82eb175474241678cb2366c0b38be51b36059c4018175032201441d181bb03720c4c8a68de28377366c40191751066002409c919121a206440288e7f037602ac15886c501f637720ddc3a31b3606ea1d1cd9b100645d44198169074606e436286969b37200c0ba88330272464432c860b0c2a06f40d581ad21ce394c7468e191bc613442618e850baa13bc686416782ce200c0ba91751066002409c919121a206440288de51b3602ac71386590c1618542688dbb1cfd366e40180090272464486881910d5a1eb43668d9b02e537960b3880302ea45d4419800902724644868819100a205bc6f280ab0d8a389e0dc8daf9ca60ac474646c5827246440c880c5016e014432c8e7f056238446ee8e5d098613bc6d78e590d8a10543c6838f0e920f6a6f2c1750322196435586af0f561e7437086c3037614540dc83131c4e051c8a98dae83771abc3ce86c30d561eac37088030012064402881bb1c2a37940a381cb20fa46226f2c803018a02dc32c8ded09de37a420a91c107363792401c17522ea20cc0048139232243440c88051023a06d47138e531d1a0ac405586ad0f5a1d4470c88031d0938660048139232243448ba819100a205d44198e8d1ca60ac405580c5016e19646e5c41523820e6c740416782ea20cc00481392322434402886590c1618540b581671b9606f40d481ab035a439c6f184d11ca63a3426182b11a1a17548594dcb874606e441983a31cfe06d409c91910cb2182c30a84d10d2e36ee1588ddd1cba130c68685e91a251a5e1d181b5027245d4004919121a2064402880ab0d5e1e743618e151bc236bc2618e7a874705d46e58e1682eb45d4419800902724644868819100a246ec05586ad0d5e1ac43d6879d0f1a1b343a3877d14361a5c0d481ad06aa05d41d181711b3703e407d8dba874706b40d481392322002406280b700a219648d0832f2386377472e8e59098610541c783da86ab434432c835517d205dc07d906286ab46841978ddd1cba19ac261852c82eb002409c919121a245d40c88051106646ec0558a1b0d2e06b40d481750d5e1e743a386ad0f5a1be4366835502d6366c748823f074641b413c82671c3207bc6ec506d818a02c405b865d0cb2024404b80190096105421d43a38c2a182c26883a31b7241a46ce4e918c2a182c2688085030e0e8c6e990691b753866004813923224344133826b03de38d471985d5239137460558dcd8d561eac34980649b37185430584d11cc237748348e5c943720cc00480c5016e19648e2841523820e6c6ff469782ea002409c919121a245d40c88051106646ec05586b10f1a1df4357879d0d861aac3d586e10d2e286c7308e5b1c22366c8718e5d0cd615242954d9b8d2e05d40048139232243448ba819100a220cc8dd80ab0d5e1e7436186ab0f561d6437080c5016e196472d8e1121c6397427785491cb211a44e5c41708211a5e0048139232243448ba819100a220cc8dd80ab0d5a1eb437c86cd016202dc34b8dbd1b360cbc4e58177001a03e41338dcd04f2012c0484d9b9d22384234bc355059a1a5c0198d9a8d2f05d40048139232243448ba819100a220cc8dd80ab0d561eac349865d0cb61a5c2af81b71ba2375c6df814300c537460c18dbb001204e48c890d122ea064402888332376430234bc139232200248688833237645d40c8805101561abc3ce81690d86196434b81b70a6e12d46e88dd71b7e050c0914dd1830636ec6d7c051028e048a34bc83302ea05ac34b81831b9e374c6e885490cd62fc234bc139232220cc8dd834322ea00248688191018a02dc32c8e231c2238844e586971c320e6c20a4175801204e48c890d122ea06440288833237602ac358878d0efa1abc3ce86c30d5a1eb43a886ab0f561b846d791c502ea398472c83952386384486290e31cba13bc83650c582724644748c1831b8905d60ba88331b5e471450dc32f001204e48c890d122ea06440288833237602ac35687ad0d9a1aac3d5869306aa08fc0328003006605c48628e0c939701448db4175906636bc8e2832f001204e48c890d122ea064402891bb01561abc3ce87470d5a1eb43a886f90d9a02c405b81a9035a05d44e58e911bda3ab4750839301f617540b8826b080a09e420b8087012e36da016c051005a01924e5c051239a19ac7498ea31bde0e4c8df4175835a06a44198daf238a0cbc0048139232243448ba819100a246ec05586ad0f5a1b343408175005a013402583a3239a19ac7518def1c6a0e5407d81ef00250e8e6f68dd11b6e03ec0c3817082eb) (q (ReplayFast.packedGroup 6 0x67c03b805101561aac3d58759223a146c346846d1c8e168c74b46f38bda020c00d91c7033e01dc028865916e2031c151841507361bcc8c882bb1caa393c01a80d71ba11bce2f68b71018e0a8c37982b91fea454e06b80d9224f43147ff8e6a9feb006c32c85ed010610541cd91c7033e01dc02880ab0d561eac34991271c4f01448de8e928de717b4041865916e2031c20a838f0822105c151801b1cae39843798ff5019a389a5b8c5ed0036471c0cf807700a219648948b71232246ec055914d0a76470472a514da322396c8e38077033e01448dd80ab0d561eac3ac8e610cd635cc89bc5d908d544a604180090196035c06680d91c4e09dc00f80c908b239ac8cd8db496e3006c1a183570bda471c0cf807700a202ac35587ab0d3e2dc4893c66b223b28cc0b58c04a1cf00bc04650d58b462ca27fac66b0036471c03b819f06860d5c02880ab0d661dfc3c78e571c6e17be2d185ee96e3020c03b80090cb23984139827704f200a40fa84131c6a105c7fa8033011a36e22f6c4ef16e2447427785ed1cb2006c85a45ed8036471c03b819f16e20a8c02884ef057239a406b85ec96e3006c2778ea321aa396415891c7033e01dc02890e70156035406b8e1d1cd242645b88e84a1cf006c2778ea321aa3964158819f00120144357879d0d861bc485a8e8506d20c348608e4521ce1e2a87ccea30c26182c87c50d5803613bc75191c7033e01dc86a80d7019a39a48cd8db2a23b45a474250f98b6244bc5fe45ed81561acc3bf878f1d460b0c15c8e851cd219ac2f685db21d9439e18f90990d2e41ac70e50e38cd6301286bc54917e121464288266a1ab014404081fb04ee39140f582b5225e1492860c05120e942d65b88ea2a1270144746506d888a014487c467f80a20f7200dc01b1cf5163e83a91570b1d059e02881fb04ee39240fa82b3014238ca00dc16708ce41b416282c9057e0a8c06380b909de067c00d80770cb242d47ff8415071e430486280510be21664849867f1c85424e0288453223a424a862c0d7019a36a2849c051212543060cf807700a2389c72b80cd005e114c6e850b5858a0b2415f82a3018e014472c8e691c8a035c33f509d81ae114c2d08b288cff07c42f885990a4a14846024167a0da0b2c15180c7017213bc32c81671d063a147438411082a105c1c786f282cf41b416482bf0546031c05c84ef033e01dc32c8167213a104420a8417071e45c433f50af8eb211aa33fc19f00ee19fc7358e9701ae114c594467f833e01dc02880d908921bcc33f8e42a13b014474f8e4501b211240f88e8da2e21492428c5db04d907560408277003e21420b3c4ef033e01dc32c81d502ce020c23080210829214632f808104e609dc06481f51d190c3e25a813f026d05d6028885082cf13bc0cf807703aa3a0472b817502cd075674f84490271006e73d816b02da01dc028801b03aa119c83682a3057e0b2c162887f1ca60c3c73280cd005e09f488880889c33008406441d5803601dc32e86591c32020c2308411082a105c1c7839b0882021483682a3059621fc0ea8e829c3313bc73b401b89de19641978e19003e006c01080bf018209dc893507d9d4a01dc222907d1cba0ab489b507d9d4a111403b808104e642bc16e8e6ca0db13bc73b906988c217d280fc2cb0be93866277832f1c32395c7408e949d1b039c1504e8181020b1413b80290cb2118420a4e19865e13bc0b5816d00ee0024028865908a6059c0ba846701e211746e68e591c4e020c20880cd005e032420b808b054644420bac45309de01dc004865d0cb204e404184610822105420b8029071e0e6c220817501c61bcc06482c51cb504e60288e591d3e02040fd82c501b204e20b3c45309de01dc028865902ce119c22e8dcd1cb2384471380830822035401784172232379615185f49b9b1174490c2c50be9059e22984ef00ee002432e865902ce020c2308411082a105c014838f0736110404281750de6389c16282768de701dc0eac0d9213905d615182a9019209dc0728e4e82cf014470e8e5901aa02040fd82c5027309dc72281f5056638c4050c0ab00663732004c0c3018a00240b380cd01b202846cf8e051ffe17d48e240a182ce036406680c50186196470c81ab035a02848a381d50bea04e40ba8e891d423ab419786f282eb04e40ea8167019a036406280a1228e38640d586591bca2f8c5f489210cd605d2490c1d50cb2379406180c50bea38640d48def124212f45ea4de58272030c062816701b202842fa81d5019a451c70c81ad035606a432c860b0c2a0cbc6f18e8d1d0a175489441398186031409c85f503aa38640d681ab0352464432c8e531bba3974730866b1242463c68949219c3206b40d4860b0c2a132a0eac167019a036406280a1228e38640d681ab035204e48c880c30c1618547418e571d020cbc2fa8e9d03aa3a8433584cb097a2f6a0eac0a11c3206b406180c50272059c06680d90bea3a748c88e5703563a0c19781a91d02185c30585d5029624840ea901f174d028670c81ad035606a40b380d9019a04e48c886590c1618542688833014241b483e832f17c62f545f490b30baa19ac6f290691bd942ce75684c31bdd41f630a860b09a219647448de31d1a3a1c6d684c31ffe05d4686506d8c2a182c26886591ca6377472e8e61098619ac68940a19066) (ReplayFast.packedGroup 6 0xd48c5808ca337020c32c845f001214f420883430cbe196c72b8455088e398472d8fff20d23fb423b8da7057e38441c481851c9e0db44e64e358cb2002422f8541096a020c20a839b071e0084014834300a238d40fd8e8104ee0d5c15c80ab0d561abc3d5879d0d261d1c71391052336390a882c05107b538d632c845f010610541c780511cae2f5c3a3879d0d5e02ac1519069237508ae00d910520be38d415b819d003601dc02880ab0d561abc3d5879d0eb21d1c11591911cb2395c8dad19100a219641ca8bd708b6396c8c7c46f228a0f6a5ebc00900a219646d1422b9c6a0adc0ce801b231e0d64115819d00ee390c15b805101562f5c05f919b81021abc3ce86f10d561eac3818693056e00240288e6721c609e413a802503d607d41128e2f061a0c448448de7027e04d2871c2b705a12f5e040827304f21aac3d58703056e0b44733422b81020adc03b819d00a202ac357879d0de21d1c35587ab0d2600241fd8e45225e089c11581eb00220014186831104ee0f8c0308de9017e12d45eb43fb80ee014405586af0f3a1d1c0048659072a0fec5b880c71b47150425a83da96e3020435587ab0d26014413b81f516e238921fdc3950102014405586af0f3a1d1c00486590b460f8c25a8541018e09dc0f5852486b3020403b805101560ae4143846d04e609dc13c81eb06b23a5435687ad0d021aac3d5869f00ee01447178db100660fea1acc07700a202ac35687ad0d021aac3d5869f1b4600cc7188e451b4a0e541ac4e3180a2438a6d1c6ad0f5a1a0435587ab0d3e01dc0288e311b460e54017835986b202228c7c2b700ee067402880ab0d5e1e743a38e591c6e395c887c00900a219641ca85a307c641b425a8e5b08b6150271ac01b220a3a8c82f8e61010207ec1a18357033a01dc02880ab0d561abc3d5879d0d261d1c74e839501020024028865907b6019425a802f006615046dc8e35018e443a8bac6af0f3a1bc435587ab0d26398404081fb1c9a0d0c1ab800900a242ec15c81ed211209dc112813f003e00941868311026a37ba882c463220a459e16485f4a20b43c4893910522a744a474a8e57088a373474b5129889a111c72c8dcd1d3d449e15482b31c714416231819d00ee014405586af0f3a1d1c37891271cae441416290daa20b01447218e5701020b1488251278cb200242318541096a014488e839507b5447672c8dcd027143c62319198a1c7168c2925063a0c601dc0ce832f21c5418e06680d920c5438e75682b11d32115459490d7980a17945ff4e19882e11aa5ebc13f027521fe2ce8bf88d1b392475686130c163a642f7c5b10bdb168c5fc446d8572466a00dc01b1cf50fee873808907f60d660b480128037006c00485ed08da17bc1ac868d01aa033406c887f058e39543c5468d88da006c2f685ef06b239fc1588083238e067c03b80510cb202ac35586af0f561e7434f87590e8e38643c58e651d061a347438bd710fd1cae13e872a9c33006c8e38077033e11b42f685ef06b239fc158805101561abc3ce87470d561eac3ac800905761bcc70c8e7900121bcc32e865b223a435c346c08300a21a3270cc00905761bcc03b819f056205ac73c82bb00a202ac35587ab0dc2002470c805101561aac3d587590d5e1e743a380830d1b1964237846b0a2e105c1ed838f08250d660cf8077065e0d6415d915306b20aec346435980ba020c00483590196035c06680d901923a4422c866b1cd6438c06c80090106017406580c908b23a5c06b8e6b1d4f16741238ea6a1c7184c3058bfd048e169a1acc2af06b21a3687191c7055e014405586af0f3a1d1c35587ab0eb21a7c74e8e6f21e21a3460250f1810619647488ea917af09f422c872b9396439a1acd0e300121bcc8e3805101561ac43c6872b0d5e1e743a386ab0f561d64349805d1d3a3aa43468359061a2ca42cc823d03e638d45b8c03300c917be23685ed003617bc5b88bd701ae033406c887f057a449a5ebc01b0bda11b42f78b71010619640638415071e0a8c8e3819f00ee014405586af0f3a1d1c8b3801b1cfe014474190f11c7d17be2f6800917ae17bc06a80d7019a036443f91271cab1bcc84c8e1e8bdf11b400d8bd70bde39548e38077033e39fc158805101561abc3ce86f1210212ac71f4e5589563a0a2f7c01b238e01dc0cf846d17ae39fc158805101561abc3ce86f10e8e1aac3d587590c1617b430985b10012197432d86f31caa44742f78bfd2252435e74190991c36157c86b51298b46206c71f90991c1d17be03b819f05620144055816b0bde38f288ec68d1ce9395672a8e968bdf1aac3d586e1001217bc70cce831c3242642a48e1a8bdf1acc3bf878f056217ba7fac30d06d11bce04186590de53956158800900a2391c74381f10b460da4186822c9c333a0c1b2909906d6073c70d4bd7803611b45b8c32f21c639fa379c45901e6386420a468d80a2020c32c851f0a360f6c234838f082e104a236c5ed0036471c0cf80770012182c30a86f31cfe11b48c88e571ca60b1c1b483650f1644a4186831f06d642646ee84d11c2203ec26191250d0e05ac5eb85e917b511b600d86f31cfe471c0cf80771ca211b415182c305723a0c71f8e650b46035c594446d9ca2006c73f85ed225211b415a8e3c88db196404182770052104c20b841508b2182c30985b1238e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c03b800900a2466473f8455221e44e45eb87470f3a1abc055819302ca08ac70e8e17057a3952115c6591fda4264743416582de466473f845500ee0024887913900a2006c5eb87470f3a1abc055816502da064c3a187ab0d3e0fe41158851005e022c1fe89c497af115432c80090a8212d40288bd7071e0e548bf912f07c145fe32c91498106105289cc2a305620ad41ab8e371c8e02040799131a0ce03225ebc45517ad443e016816f233239fc22a86590036002429e85430a8212d403b8051221e102c89c85a3226238fc15890990156064c707513980a205bc00d86590012150425a853d0a8646648928e7ea263196489785a30106105471b802922fd449622a911387f60f82205c4550cb21aac35787ab0f3a1d643a3846907b60f8420b838f081644ba887c16f233239fc22a86590036002429e85430a8212d40289105872a0f6c1fdc7430f560d663ac846e82df39d400d845b1cf200b400d84631cfe117c221807700a20d64158816f07f61e2c74285d517fe05b405586ab0f561d6420d846a8d1f1abc3ce87470d561eac3ac80510d1d05be00d845f1cee05bc00d84631cfe0d647fac5d517fd05be1fd801b08be031c016800902d605bc7fa8e8506d20d9484c830d063e0dac70e91251bd13fd622180770036118c73f8359056201440b680ab0d5e1e743a386ab0f561d64347c659072a463a1fdc01b06b2117c1fd8e770036118c30586130b6239fc2ea913117f10fee016801b08c639fc1ac82b108be110c0638077001201440b680ab0d5e1e743a386f11c7a07c42d1906d045a3fd474243598036118c016835907f646443c58e5287f7006c231845b06b239fc22f8443018e02ec0b086130c1616c4347827304f20fec0b68bc9a1ae2fea1fdc6a100ee01441fd90ed1cd11a8615582b51c711a3e028805f1c9e38dc2d1911286b3286c016801b08c639fc22f845b088601dc02886130c1616c43508bc917820d642368e531c6e426415a910f22721a3a1acc02d1b5a0d6484c81931b412f0632e8085083a10f45e04bc9a25e2fea5e0cbc3179217945e046a18036110c03b816d02d61a84135835908da39421acc01b08c639fc22f84431b4e0d646d246a18036118c73f845f088639647228359856a0d62135c02f072a107404586a30d421e743d687470eb638d2016c01b0cb200b406a80d904d63a5c7f68e1aa1270c44748c5d516452ed622d8e9684d7006c01680d5019a03646dc807d01ae2924428832f0196002402f86590c26182c1358ea7233208ac74885b11ffe104472384310b460fbc5da4ea780ba0aec064426b8036117c1354db98cb236d47f68da084571964309860b233216c41158fed1c3a388c70785d50bd908ae74f8ea90baa08aa524c6591c263fb473548518cb21bdc7f68e1108da368237bcdb508da396a2f7ce6108da36e2135c02d01b2033406b80a30036014422d84631d263a7c7358db5072a11b472d832f0baa08ac13587ad0e8a3a9c1ee426b8d9a1be43a8826a8457184c30585ef1c8d00b600d80090cbe1964115825f055e0cbc016845f0a7a44148a486f7228a399c428914722ce424c042827d1d3a179c14e8a4890a3112c8b38e9c8def020c32c801b08be10541cd8e8f00ee390c0f8803500a2019434987ab0dee21428dbc5db04cd4526882801b005a08ac22391378106196422f80090a7a10441978e7908ee2eda882c65900360024016845f0a7a150c2a084b5010610541cd838f0822105c11582af033a01dc02880ab0d561abc3d5879d0d3e1d643a391051d1e00d489b8e43228a399c234914704fa02328a2c0830cb210541cd802108220aec37980c901ca3ff289bc02d0106196400d845f082a0e6c004853d0822105c1c78541096a08ac1578077033a014405586ab0f561d64357879d0e8e441474780350d5a1eb4340869f0a8607c4009816908d24522016c01b005a05d474a822b005a0cbc1ff8bfea1270d0c32f86590cb63a5c7338fed1c360e241b68ba682eb196400484430a7a150c0ce8051089a111c82f8e9f1fda458470e82bf02a639a41b6806921ea0742016c22b055e067403b805101561ab43d686cd0df21d44016817504d63a520bac02d003605d474e91672125438e15d85f4a127006c0ba822b055e01dc0ce8e4303e2424c74e417588c63a72016c22b055e01dc0ce805101561abc3ce87470d5a1eb4197801b0012196401681750a8212d41ed86f900ee00442e7826c82eb08ac1578077033a014405586ad0f5a1b3437c8751005a09ac35587ab0eb21a4c197801b08b63a7c0ba913704d9419602886c5800e0192135c32f055e067403b86c4805b006c135802d1d46368e231916684d7419473b402d84560abc03b819d00a202ac357879d0e8e1ab43d686f90d9a1aac3d587590d260cbc00d80090cb242b46d18e3507b6105c1fe841d096a00b441d826b0a8209e405a8463012a36e2832c22b055e01dc0ce805101561abc3ce87470d5a1eb437c86cd0d561eac3ac832f003642b46d1800900a2196471a83db07fa12d4136854103e2118c7264da38012014432c8da31d27116c2318ea89c6b014432c83db228a11a2115c19d003601dc32c822b0106117c2088415082e00a41cd8e3523363a0413b8275057209e47498e9d1cce3a3c2258035228e41948714e9388aa111c7498e911c4e) (ReplayFast.packedGroup 6 0x1e743a383d90d5a1eb43a886ab0f561d64349853d0a863a7423484170f863a546dcc08308211f0e00d807720ca10748d88db108da395a1ecc05102dd0d560ce8165003601dc028846308be0d5c05586ab0d5a1abc3d587ad0f3a1d643a8874706aa390c7228e4d072a1f0c71a435580ee067402880ab0d5a1eb43a886f90d561eac349860b08c6184c2d8845f0182006c1ec8e9506aa419420143d980ee067402880ab0d5e1e743a386ad0f5a1b3435587ab0d26006c004865907b20cbc0bb8be101ea003c00180fb0b460f6c031830f1bdd0f6603b819d00a202ac86a917482cb05941ec8e829a63112474c43d987b2059400d91990aad28fe02880ab0d561eac3498065000a14923e4c0ef03c10f660b283d91d051b168d884031ca610742368dac87b3059400d805107b21aa2296c66b0a591aa600d85578cb23a6474e84158cd6352a1ecc19d0886031c05d807708c23a5472182b301561aac35687ab0f5a1a7c36686f90ea20d542018007215a395c23682731b6209e40464355856602d405d8077082e106420e8e8f1b6211b40258e5722d602520b2c01b00ee014432c86130c16111c0b2919906ae16c41aa8e891c7e39fc0cf85a30156350c35586af0f561e743ac874708de14740b7435582ca46641ab8447003601dc0b0800900a2196430b860b033a02ac35686af0d621eb43ce878d0d9a1d1c3be816f096a1aa407783d901061054010802701920ae42ab835487b31abc3ce87470d5a1eb43a8860b0c2616c4223801b00ee0f6433f86c5225e168c20187c3a36210743a6ce3708da3692362c4bb1d590f6632c839507b23a84751866b1a851aa6028844723321abc3ce874702de1ab43d686cd0d561eac3ac8693033a182c30985b10cb2101c35480831c321042354c4670cb619742af84470d5219fc2d18e491036383a203c4670cb619742af801b0cb23ab471191750a92101a354c01b00ee014432c8007001e0e541ec806302e638740e18d3082df0f6c1f0838f072a45fc8978ea282cb111c00d807700a21964309860b02ca3a2471f819f02de39fc1ab85b10b4602ac6a186ab0d5e1eac3ce87590e8e11bc28e83e082df031c223801b00ee01442308e85072a05bc205d15720d905be3a287470f5a1e743a886af080602ac20e82ad02cf36b42368e5282cb111c2338077001201440ce816506ae119405586ab0d5e1eac3ce86930e8e05bc25a8167081604fc0318007006219fc6e985a31b85155e192813c82cf01dc0ce805101561ac43c6877d0d5a1eb436680c70176006c0b083552166059c13b84c303d638c46ed416f8d5e1e743a386ad0f5a1b3435587ab0eb21a4c0ce80b50176111c00d80770012014432c83db07c20e3c003800f0826018c0bb8173082e04fc197846922ea150c0e185a303c2383a0b2c19d088e01dc028816f02ca02ac15984bb1c91102e060836f8c2e182c192813a82df11840ce80c70176111c03b805102de02ac15782b3223a38dc1ca846d04e60f6c6d282790e9a107435490e682df014435686af0f5a1e743668747005a0f6a0b2c461018e111c35686af0f5a1e743668747005a455c33f402d833a006c03b800f072a05dc197911c8037002400d802d02ca032c06a80d7019a03643478a491b720af484c807d1c3e116c8984165803605940b786c5058e45743c5416f82ca102c32c801b001205bc29e802d00be0aec11586c506d20c7c2ab80f3147e057475387c902d61f0a0b2d0bd0d8a0dbc362840b02ca196400d800902de150401686170c1608ac4c882bd01e60da48338329019204bc03e8e1b1b62054c0c287c2a17b05bc73f901f0d89102e233801b001205bc20586c50956264632c853d0cba196c84c85628d8b05940168e828d4302ac85e8122881700b40b78165203e3a0a0b2c01b0cb200240b78541096a00b403b805102ca102c35091671cfe1e2c22a8e650d1e0aac0c9815301561aac35787ab0f3a1a4c3a38063000e0f6a350c40b02ca05bc016801b00ee01443628e7f08aa2f5c35087470f3a1abc055819309561a3e32c868e8d8b05bc0b2840b1bca1b14226801b0cb2002429e802d0cbe17d405c82cb058a3a1c7328e851ca63ffc7f684111b5a0a7470b8477030a09f44c846c58816006c32c800902de150425a807700a2435c05586ab0d5e1eac3ce86930e8e1b141ed50d7805a006c32c81930bea0b2c347ce871fda385a205c1650cb2006c004816f0a7a150c2a084b5005a01dc0288447081646448b38e7f0f16394c158846f0eba1d843ce872d0e8e1ad41f080ab02da435a205c44702ca196400d800902de14f42a18541096a00b403b80511caa39fc350910502da02ac347840aa20b435c8924e55888e01442fa82a305960b147298e3f03e239541ed838f072a45fc7424e558e961dfc37a9171044d059632c801b001205bc29e8541005a01dc028860b0c2a05948a282bb1caa08ac8718e7f20be443c158913b0156444c8828e84a27705840c9913b1c2e44e618f8368a2270e5425a80510d5e1e748d1510fa32219642a0860b0c2a394c882c369063e133272ac1650576002432c801b02de14f48a291910a8212d40168077088e17d473f8e551d0a396484c836905623874186831f032645546f44e5580a205bc00d86590012150425a853d0a86111c88249c58b32444a0b2c16f005a)) (q (ReplayFast.packedGroup 6 0x2432c86c50746067489d909901de36ac064807d010620e47418dad1d0a058c13543a38746059400482bb06d20c7c18690990d8a46444c88e3087471b140b2852b0746459c2038e828aaf155c7424407a322006c00486591d3214f474e91451cae0cbc5f185d51d290e8e03b805102ca14ac1d180ab1d1e101c741452b8d8a05948c8801b00ee002402886590a5634cc0dd80ab0d5a1eb43a88daf1ca639fc7448e350a7a45147424daf8d5e1e743a386ad0f5a1d4436681652322006c03b800900a219646e585410a7a12d48a283db20ca003c6d74dcb803601dc7568e5d20c638d4750452b8d8a05948c8801b00ee014432c8e8f037602ac35687ad0ea2101c7298e7f1c6a3a140418dca880f1b140b282bb2322017400d81610012196420380ef019220e444c866b2341101e358878d0efa14540b2919100361964203866b17d214ac19785491c213a3e3628d33a1c60592362c6c51ce9342e6f3906b1c35264603b80511ca20ac405586af0f3a1b0c6f09189028e3852362c6c502ca002415d8369063e0c341b2836b0686426489d9191003601dc02886591a6639fc6858e7b08be264415880ab0d561ab435787ab0f5a1e7437087510e8e1b0c09384b50a6e150c71a8e1d1bd2051c0e84e35872a46c2093c3db001e0e540938de89a17006c03b80510c16185428a8d0b09a20ac405586af0f3a1d1c86686591d1d34ce2318e7b0c2a1b140b2800905760da418f860b08c6134423390990cb619742af83432276464400d807700a219646858e35015642b41328d471a66147468650ad8cb22fa45ee851d17a938d623086c502ca002415d8369063e0d0c84c913b00a21abc3ce86c31c6a38746f4814701f6130c0914e358d5e1e743a381650576102a685c6150c161344233865b0cba157c32c8e111bba15242618d0a8d8b1b14741816523221b1400d86591cae223e1978be48d8b1b140ce8e708d8b05948c8888f0376006c03b8051015638d435687ad0ea242b47448e7f08be3a141ca86c4a15b05948c8888f037601dc02880ab0d5a1eb436686ab0f561a4c71a801b21120cbc852c17700060192844d1911cba117c832c6af0f3a1d1c35587ab0eb246448da8e589c6b223c71a8e709d1f34341f085e51a2538d603b805101561ab43d686cd0036196471a832f17d205dc33580f91ba538d6233914d02c9223e0b291910036196423184611b56223c7418e5707b23a526d5c19d033e3a22447c07700a2223c0558991055e39c24c8ca1b02c9223e230816505760d568ab802d8d5e1e743a386ad0f5a1b34836867f005a3a120b2c00902ca0d54221888f23320af473f84551d2e1bcc82f488f8886119c22389911a610d560b282bd0012419c00d865906aa36ac4478e4701e61bcc8cc80c91c8a39fc04088910baa38da447ce751b560d540b282bd0012419c00d86590c26182c8cc8e7f0b62168c73c888f01e603226d5c35502ca002484c801b0cba196432d84671322157c6d58e0f1c92152469a4daba1321f0c15e8dab1c6317d473f435586aa39d26d5ce2f08ce002415e8369061a426432e865b0abe36ac73d4e2fa13238526d5c07700a20ad400d86590a9234e469985e51b350d560b2909906aa064c70a435586aa39fc71e800902ca0af41b4830d00ee014415a85a31b350d5622e83551cf1366e85b80aa86ab059484c84630f860d5473a47c3833e064c710435586aa38f21fdc2ad20e90d560b28461057a01dc1aa82ad22ae39dc1ca906d003601dc3a287ad0ea2100c20e8e5108da36aa1aac009057a0da4186805101561abc3ce87470de20d5433f801104590d5615e915682cb0d5400d816523320fec74145578cb20204852889087f739fc71f86590c26182c1fd416582ca0d547438e3f00361964309860b08ba3a0c2d886a91cfd0d560b2801b06aa110c2ab91990f862ece32c8443001214f400d905f1d2e020c2088fed08ee366c4f147c38cb2110c004853d0036058422a905f1d52020c20886f308ee0ae48d08bb28aaf1f0c8e38ead08aa155a3e1c44323310d561aa81650f86067403b8051001246641ab80ab0d5e1e743a3816f17ae1aac3d586e10d26196429e85431d2e3fb470d8153039a42240c28e2f211e36c20b7c6590012150425a805102de3a723e1c01b0cb2184c305845b08c63a4c5da8e4707f716c4354435582ca006c004865906aa46641fd8e491c8e393433580f317d2225c44c80c9065e467a1fdc19d00ee01441aa919906ae02ac1ab801b0cb2184c30585b10aae0fec354c5a31a810fee35687ad0df2006c03b865922ea0cbc0f891b717c50d560b2835506ae1aa40ce807700a202ac358878d0efa006c309860b0b620fec7248e4d0a5b12ec29643fb833a01dc02880ab0d5e1e7437880c70176006c32c83fb0b462f846a1832f069e19ac72e910304590fee0ce807700a202ac00d86591d5a3aa48ba8459216a0f6619785d317c50d56063819d02ca01dc028846108ba3a7c7238e97072a0acc05586af0f3a1d1c8ab83dc82cb1f0c1aa8e3f02ca002432c8e310a8214f48cc84b50a863a0c1fd83d89c63006c03b846308be3a0c73f8e850b460e5483686c50e8a38663d6875086ab0d543e1c443088e112c8cc8e9c86ab05941aa919906ae1f0a6e1c081057203223e1c6590012150425a919900ee067402880ab0d5e) (ReplayFast.packedGroup 6 0x49c7274007800e110c223844b1d3a407c20a4557865e0c4458d4415888e112c74e84430bea0b1472b801b081719644478e82880f43b429282790ea90d561a582d4861f01dc02880ab0d5e1e74378801b20e2089418686be8143105473640079cea058c00d86130c16001c050878b081506ee2d881648143001c050801b0012014432c81bb1b5639fc2a0853d02ca12d42a189c48377001c18791910376006c050807700a2196405586ab0d5a1eac3d687590ea20d5473f8e531c6a224c23589cb1d090d56003830f232206ec03b805101561ab43d686cd0d561eac3ac8693003602840048355065e101a1aac6591cc2352c237866b0a8614f472e430f800e006c309860b081501a630586130b6219647328e391cde39b4016c66b0b46350a003c0a1203e02848b380090cb2001c0ce8dab0a8212d472a40078142058c03b800900a200b48e980ab0d561ab435787ab0f5a1e7434986cd0e8e1bc4203832f1c7e28fc83a806500d216641868007027e17e41ed80bf096a047c09d8de2824f01dc028816323a602ac357879d0e8e1ab43d686cd0d561eac349825f0036002432c9193106e05dc07a800f000603ec1ed8063061e377a016c163024e00b489382a71c7d00b6050807700a202ac09c8e81058a436c016413980ee38dc8b88a3e824f058c7328e4f1d0204e2050c163003619640509191024e1e2c1aa819d1b5639fc729845f08133a142ea8d4486ab006c0b180a12322049c3c581bb00ee014432c80ab0d5e1e743a383551cfe173c6a24407803601dc02890a486ab19647298e611a96351433585e51cba41b422f8e58824f0284063800908c6049c6d5913921b1049e23084630142464406381630036002402886590c1618541aa8369061a0c7c2688407024e0a942ab8d0d04ca2f52093c07700a202ac357879d0e8e1b0c0938e7b0812472a2abce6d0986377a203ce5d1cb237741ca90bf09861b248ce83da86ab1184063816300ee0144203846101424644063816300ee01447298e4f05520d52050c01b0c26182c050840b8b6208ae73f81658cb2352c6a285e51a81029673289911cdd028606381630012014423180a1014a067c6d58e491cda0d941b4836b061a05942c78e5c82cb031c05d827704e607ac13c90aa8143118c063816300ee002402880a106d20c340b28e491cda0a9c055912b045505960b1816504be102c8ac82ad1c71102e0b28009018e02841b4830d08c201dc02880ab0d5e1e74378840921823912204c07700a202ac357879d0e8e102a0b2c0c70142118405d816300ee01440b2827703ea08ac20482a71c8a389401980650d261eac3a1840a8813031c0b180511cd246941ca803300ca1a4c3d5874309760f6a115c0c7017600241b2836b02ca09cc13c805101561abc3ce86f120e200240638369061a02ec8778e3882cb393c71b82a702c9028623080c70176058c03b80510aae08ac13b81f5027238fc7328e2d054e028209cc46702c6006c03b8051224e04e405583950d5a1eb43a884090bb2100a2abc461018e058c03b8051080f474c1aac355015508ae063816300ee393c7298e37055205968ab8a3e82c700240b282bb02c6110c11584070bea471c295cbb31d31101e115844305761134229826b0de6466482f426b8cb23a9474f91450a7908ae2218659088e1114698853d228a3a520b1c165057600240b1826b033a44ec84c822b1b5509ae0b181650576464402e801b00ee0024028865904d6101c84c836506d20dac186831f0a5617d473f86c5056202ac357879d0d86155c07986f3019201f444885d50fd238740c28db28d8b002472d8e111bba03cc0a380fb019245ec03e81851b4d14ae03b80511cae14ac15880ab0d5e1e743618d0a8aaf014470f906b1bd5101e135816302ca0aec8c8805d003600245da85f50aae101c3628d128aaf3a1c73f80f30de6155c06446c58cb21b12689c6591cc2394c72d866b01e622640644bb5976a395c2958e831d32264632c832f0cd62fa2295ce9d0747117474b426b82ca0aec00d807700121964135834306d20c3418f83a3233239fc68980fb0a5639ec2a0910f096a0ac434343a384d6059400482bb06d20c7c186909902c6464400d807700a20e8c73f8d130a5639ec22d845f1cb63a7c15889908a57182c30a851509a214aa689c26b02ca002415d8369063e058c8c8801b00ee01446f58ddd0de60ac46f48991815638d470c86ac8a5701dc32c80fb0986343468985e90d0d0e8e03b865d0cb2182c32d861508c611741ec855f09a2396c6f590ad01f6130c68682650d0d09ae0b181650576464400d80770012014413585f5037602ac35687ad0ea214ac6d7807700a205948c882bb02c609ac2fa81bb0156017400d80090cb20e8c362c32f17d220e433580c901e63aa2135c16302ca464403b805104d60f640dd80ab0d8a3a1c22d8e888d8b1ab43d6875102c60f640b29191003601dc8448dcb08b6117c7498e351d3d0f66231845d1d4909ae0b181650576464400d80770012014413581bb01561ab43d6875107b214ae7298e871cfe1bcc71a8e8487b301dc02880ab0d5a1eb437c86cd003619641d1832f17c605dc00691b68747058c0b282bb2322006c004865922ea396c33586f31a8e173472c426b8cb2118422e8e9f1d0e0f6472d416382ca0aec02e801b00ee))) (q (q (ReplayFast.packedGroup 6 0x39740dd817483ab17546ee4009801241ea0ddce610b4638da0bace611c6e37740b1c66b06222e32093c2b31c6d029618891208143427c349406988ba466200dc1a1034a37b40c08e06800f002400380cb01ae036400d8069218a39ac03e84ab0596117489840698036001c06a8e2e8037001c06c80d701aa006c03480a1024e29240528e6c824f0284004801b000e035c06680d900d2049c32c86130c16058c15d86f302ea39fc7428e830baa091c74585a70b3a34fa0bac0090036001c06b80cd01b201a4093816305761bcc05080cb0cb20cbc5f188391d4e116c0ba8991232905d600d806902c6196430386130c16196c11f82470b223abc2d3865117be2f842da8be682c70284004801b000e035c06680d900d2049c32c81631b5a39fc7ff840882df38fc73f86590c26182c2d88e830b4634fa0b1c01b01420cbc034865917d22f8c309860b0b622f842f28e7e8143006c00380d701b201a406a865902c6292473280a11cdd058e004801b000e035c06680d900d2049c06a86130c1617bc428816300ba464415d8e5d0de6344c5da82471cbe169c2ce8e4082c7001c06680690bde006c03486130c1606ea093c6590c26182c7358e871d521bdc197899117c62fa475285d50bca3a7c5f0845f04d616c2034c00701ae006c32f865b00d211748cc8e65080e0024034845d2332001c06c80d7024e3994197801b0cb2032c862807d106e032416483a280d3001c06c8e78800f058c00384ab000e01a4221901e800f01a40b1801b0cbe196432d816f02ea471c0ea830f000e0cbc5f18be90bce3ab47f683891c460db45cf400780d205d48e380071cfe07ec744417580d205d416484430be905d60ba8e830036058c205c65f0cb60e8c203c38506a90e8e30b860b06490c7e0ef855c82eb0e8c18f816f00d2110c003801b00121964226845302ea3a24742853d0d1e020c7ff841108ee36b40c289e282eb01a4229844d000e058c00d832f080e44dc0ba440784be197c32c8ea11ffe0a746db827d14890e8e0b780071d0e3a5c0348007089a114c74f91371d490c7e0b18e6502de0c7c73343558d7e1a6a18fc069000e058c22684531cd244dc736416f80d2001c0b791c71cfe1154295430f80d2471c0038ea91d4a07ee22a8bb283ab4394737416f80d204e47298e5708a644a48cd8e5c8273110c49041279cd6393c16281d480d3058c09384ab024e0b2c003800906d201a409c82a502de458418680771c8e0c7c8b38deb07460f6407d819b224105be0348139054a002409382cb06d20c34003807700a241d437a877f0d6602ac0cf83d90be904e60348007024e0b2c8b1800906d20c341b2836b00a2396c04081fb20fe09dc723827903d60a9c8554127803605bc205816f0272001c187807700a201a40b1812723221a9c05586ad0f5a1d4435587ab0d3e006c32c83551d0e39fc71a8e8501063ffc22c872b1b590d560b7801b065e19645f2416f9436049a09cc007061e01dc028806902c6049c8c886a701561ab43d686cd059204e40b78e8708ba17e42cc8b291d0505be1648007003601dc197817701f245846e741398592464472d845d0bf216645948e56824f001c187806900ee014409c835701561aac35686af0f561eb43ce86930e061b3437c86f1024e05bc741801b000e097c5da8357061e01dc32c832f17c605dc006826704fa451c1aa90911c990d56003830f00ee006c1978177000603d432c883717d20024028907521fa01841868355027e04d46dd416f824e3a0c0938e43024e001c187807700a204e41ab80ab0d561eac381806900361964203816f1d3a352c1aac6590bca0d545f14407824e395a0b7c08101561aac3d587031b36149418681eb0d7e09d413c82ce824f001c187807700a204e41ab80ab0d5e1e7437886ad0f5a1b34093816f065e38fc8408e7e82df182c30985b1003601dc32c8be317d205dc5f080f90bca374a093c13906ae001c187806900ee01440938e3f1ca639fc04085a3080d049e00d800702720c3c03b805106ae02ac358878d0efa1abc3ce8747024e393471b816f17ae14b4724416f818e2dc2093c01b02c6001c09c86a90c16184c2d8830f00ee01441ab80ab0d5e1e743788009024e1b140ea80b30c16184c2d8801b02ca006c00386a900ee014405586af0f3a1d1c35687ad0ea21aac3d5869300d219640b78e271d5a14ec84e8ea31d5e0e541f2858e8d8b1964730911f0b462f841a78d42824f006c00381390d52182c30985b1061e01dc028835701561ab43d6875100d202ec063845b08b21b1413b812704e51b167308dcb0b463902354c60b0c2616c432c8e470d523aa209cc00702720c3e0ce81930d1e36aa09cc139061e058c8e98069003601dc028865901561ab43d686cd0df21b1471f832f107205dc006826704f209f413d880d1b491b16357879d0de211740289178861f058c003801b0cbe196430b860b0cb63a1c1978325070a1afc5cf4139861e11746e68de51ca6067409c458f8806105620b8480861f01a40038e471cb63a1c1598081058a09dc139819d024f07ac13c830e80d3058c03484ab00d2001c0b191631cd501a60b18e6702c639940ce807700a2105473782b701561abc3ce8747000e006c0349191024d01a67378e6b00d2116c5eb441582c6399c0b18e65033a001c7358dcd024f) (ReplayFast.packedGroup 6 0x182c30985b1000e3634052825f02ce3a1404082b904ee009400f846d0cba185c29583250bf204d421e8e8702aa10746de89f482c7067403b801b014a020415c8277003e11b432e86170c26182c2d88557065a058c2fc843d04d639146f48ea3225e0c445c485d916a909ae32e846d087a020415c827304f209dc30586130b6244240f5825f04d609b471e865d087a0c446f58d9d1bce10745e085a3069e3322136c46d04be09b42f6874d0b1e391a136c65904da2dca2f6c5a31d2e36c42c7c41d16ae17945ad426d97120ff45aa426b80ee37bc75485ef21763a7407d85ec82c7185c3058077033a155c196801b0c2616c41358e451bd23a8c89781631d4109ae0528081057209dc00f828708da09cc13c801b00ee0674136860b04a2155c30b832d02ef09ac0bb860684d7182c30985b10cb209ac7268e431c92392c277859d16e509ae30a860b09a219641358b7316ce3a6c8598e9c84d713bc7568e9b04d509b682f9109000e364413685f90059155e305801b0c2616c482f9109014a020415c8277004a007c139827908da0a1c12f865d0c2e163c2fc843d0aae03ac0648325026a04f40aa85331b7a39fc346874d1c8e383c2a589f1083a39da346ce751c2a39e42d1854b143d17e6079845b0191163e0528081057214ac13b402d8c16184c2d880070cb236146cc8d8f1fd200b46ca401b814a020415c827708da197430b860b0c2a01a421e858f08c6006c7038e011bfa380c6fa8e051b3e14ac20e832d1baa134418884c31699006e052858f08c619742368069087a020415c827704be1964305861500363a1474381671d123a0c295841d09de378c26884c3195d163e15c85f4803701dc00d8069014a020415c827708da097c87891530a56163c7228de91d2a3a7c6d98ea105660c4407d84c301a61a1a2c7d0f10c16185c196910900ee11b40348081057209dc0f5827304f20a1c2c780fb0bf213bc303c2dd06a917e67528e991c6636dc2f6c39500721074069808d00260c4e18986a28b1f197421e86590d2e37ac6ce841d177632d41a78b4e8aaf001c1368d908a57009400f86170c16185419284c7027909b60038d851b26360c6bc82b300721074069816fa2220232052c6130c16029400d915f033a3a1471f8e531cfe17542d88e8302de168c0b68bf8803709b46fe90f1003509b68788daa82ef13bc34b83111c910296738860b014a184c2d8826d22be185c0bb832d065e14ac7228de91d4644bc1888b208a5709b4052915f0c2e182c0bb832d065e0f64295860b0c2616c471e852d8622379c6f780090bd914ae30586130b622c8c59085d51c9a3a742d082511d5d0f660038d851afa424c6cc42c9859214b2136c0a50c2e182c0bb832d1ca6396471b8ddd062206ee73086130c16395c2d881bb04d717345c440a5814a09ac70140a582ee09b430b860b065a049c8688e710c2a182c87884d1233201a419780a50a561a5c1ec8e451d2a3a8418884c3163114ae32c835516362f542ab81db123e047c6f043d98c2a182c268869709de392474c831109822c62052c6150c16134422191090cba196c2af85570d2e0f6407d8e451d2a3a8429580a48aaf196458d90ad1c920c446f643d9888613bc34b8e491c420f6407d831101ba2c7405586ad0d5e1eb43ce86cd0d8605c40e181208a5b185c305832d000e19646c28d7d1b1a3fa42ab426d8c2e182c1968e531cb238dc6ee83111bba1964305861521e2395c2688e5d098613bc5b3417782ee09b48af441185b60322164c32f05921754600866b0d190b2630586130b623a7475684ef04a20b22136c1771ca209b41288e770c16184c2d884111c7e39fc74d910688230cbc7fa8e7e86df175473f42c98cb20cbc4c88be11c9a1684757426d800e184c3058d851b1a36446cc832f0baa16c42f68d8e82ef466415f80070c26182c0bb8d7f04a210220bbc4630592001c305861504da05dc1b78d9484db001c305861506de36420bbc4630592394409390d10c1618540bb87ad0e8a09b41b7c4c706dd10262d685f286df055402d836e84db13bc8848463088601a4003865d0cb2196c6c68d8f065e0e545f4826d0ab22f72136c51d07b505de2778463088602ec07780690cba196c3a8826d02aa05dc7438e83072a100c20b841d1b5a010c04a82dd0ab2079a0bbc4630df21b342778659065e05dc2ed8be284db1be40038d851b1a07c419785d304d90b260348127081238146f880dd05924662204d19900d2394409384630592102429584111c4203741ec452b9d3e037470e4411865e196c32e855f0c16185427784c72159102674380dd1c2d0e8e0038d8101ba364a187ce610c26182c72b85b103763902093c127055e0ab471f4127824e394a164d10908c6110c03490d101560b2418783a31bf6110c88480ab0d5e1e743788463000e10246c68e3f1d06094487e85a11d15102618683551cee101e2778e7a8747110c88480ab0d5e1e7437880bb057e0e8c5488df48747110c88480ab0d5e1e7437884630c2e182c19290751c7e391472484ef06a905de133800d03e205dc72284ef1c910c3e32d865f070d0b26358878d0efa110c72c8df71cae396c72e8e1109de152425d852885770ca48d541d586da072a004c1d51bdd001e00480071bf509ae6fb85d302f907ee8e986a71c9d05d630586130b62)) (q (ReplayFast.packedGroup 6 0x19646c28d911b0235f402a82b300f6065c188822d1b3211442ea8d870dda0a1c23682b904ee09e46c18d79004a033c01c816f20c20ff40d98b790cd63652116c07b00aa001c15f80691b260e8c22280ab0d5e1e743788357045a07ac0f882771b0d0d5e15f9156803737ec738801b2322197c1ab83d9065e0b241248241053239dc2048da30c16184c2d38bc91cfd102619786591cc639ec2778a4504f638aa1ecca1b00350d5e00d8313848a0b22187c1a901910b260038d8a84d7036c0678da8837706ec70f80d31b4106ee06e80cf1b69006e00d8dfa805b011c7f5401b9ce239dc016801b0c2e182c0dd8e7f064a09ac2e68b3a84d72ea462f834f16790296052834b16b5099e14280d120e1089e277816482ef1754756416380aa089a09cc0810cbe428c139402d805a04e473b402d805a0b148a741398cbe006c0168081058a09cc13b81f5054204e4071801f0192118c0b141678c26182c2044139805a0b14040827304f2006c893819d00ee059c7228e691c3a01541b680db027241c20b3c01b005a0b148a7865f01020b14139827703ea0a840f5801f04f2449c0ce8077000e04e40b38463019203841338d8882cf196c32f8389224e067403b865d0cb2059c13380e1019211742af910904d6391c70781771c9109ae03b819d224e09ac357879d0de2455c1134267800e36146c0914300aa0db48384167800e197432c865b1b12384c73680e109de032422e855f1cd6152461d8bdd069634e2016c8331cee006c0168167081619647f684068377197c32d838482cf00b422e801b224e067403b865f0cb2196c1c481671c6e38e4707832f06da036c4188ba7173e0ffc27780ab1c921aac29e87ab0a861b8484a81ce82cf196c32f801b071200b4893819d00ee01540b381bb065e07c4133840b1c2a015422e836d01b62e9c1ff8e8c84cf006c73141bb8cb2117429e85430cb6197c1c491271c9e38441b680db081606ec5d383fd173211dc5cb41bb833a01dc0b581cf0dce1e3435891530155059e00d8163880e102a016ce3d0036058c893819d00ee0154016816703760b2419781f1061e09e473182670dfe1dfc3598e79088a452a187c0e914510b2623186590a8212d4893819d00ee393c72d80df059106ee23186590a8212d429e854300aa449c32f865d053a10f4187832f037639ac6da827d148e29141fe8a42837701540ce8077088a0c4c6d480df01561abc3ce81bb1b610c4e2228055033a01dc069841d01561aac3d5875908d10c3e23186590a8212d4893819d00ee393c6d38e5b01a20b2622280ab0d5e395c3ce81bb872a468a0b3c055224e06740b381bb065e07c41878ea5088a0b22187c65d0c16196c30a84ef098e156485642c981d201dc73680df059202aa0ddc30f1cb9059e32f865d0cb20a7421e8167065e0c4c0dd8e6b1d4a09f42778a44862736dc187c4ef081506ee32c841d14862eec13e84ef1cd9059e32c86170c16369c72e8e5b09de10745dd8cb5069e0c945a7402d8036058c893865f0cba196432d838902ce00b40708055033a01dc0dd832f03e209ac164c6ad0f5a1be4133826d84f228a2135c26b1cd6387c75280db235d09ae22280ab01be037470941bb8cb619742af86591c9e384472e8e5b02ef0db427785491875059e32d865f00360e2432e8659087a00b432f829d0cba196432d855f02ee0cbc0b384ef13862eec5ee8b9f148a021c0e38da082ef196c32e855f1c9e369c7088e5d1cb610741b685491839058e893819d00ee001c6c28d931b0e362402a80df088a0cbc0f880ab0d5a1eb437c826704f209f413d8d791b0601f4024816301c602420b1c32f0cba196432d8163005b118c2b1853c8037185c3058615003602dc06180b1018a06440168dfd1c0637d403d8055056605dc8af8e0b050e11b413984511be6367c13c8039037605bc06790c31be2145433581a9065a37542658311097a2dba0ddc0071afe105c210841d1bfe38141f3848082ef03148cc41679b6e38847528185083a26fa0b1c65b0cba157c00386591fd236546c98d810a922f72052c65916462c6c1fe8b14805b39c4305801b018a466430985b10c2e00b47228ea3225e09ac06291991d4644bc30586130b6219640db8ea10cd643e46a1816b145500b600d80c523320d5c30586130b62417c88480770322030c05b861704da0cb401681ad02ee058c12f828708da09cc13b827903d602940b38e431bb6383c3a68e25072a03ec0c28039019e004c189808882cf0c446f38dd71b3a168c0678524814b001c05281671c8636142ce82511c95059e052816704a23a6a052c6590149059e0038d8f1af236042d181851369058e30586130b62058c0b382510376390c71b8e4b065e175443f41778c16184c2d880070cb236647268def1d3a09441888eaf0b4202965908b7302d626d2016c6170c1609b4196801b018a466406180b7059200b4052825102ee09ca136c60b0036197c30b865b035206dc1928387080e0d52135c32d1bd20c445c541bb862214b41978ddc82cf06ec1978e9082c7001c6c3832f07b102961878e5c803737ec052825f02c6059c1438e2d007238fc02a801b22e639fc742807706ae020415c827703d63a0c1ca85a304d6378c07d819b00261a043d686ad0e8a02ac87980d3019e1a3c744426b9c7e006c73f8e830b46) (q (ReplayFast.packedGroup 6 0x1dc0b943df80ae0f7a1eec05707b9022603a8088880b01ec20243db80ae0f6a1f1c05707c50f8602b83e084530154114412380a6048a092c0530249100e03d8402811701d404541818c420602353c7a50f311a6e3d2871c8d2f1ebc36c45078f3a141a347c79d0dd51a363ce86ba8d171eac6fc45038f56140a344c7ab0e9d1a1639c87368d031ce4393467d8e721c5a32bc7390dbd19563c287828ca71e143ba46518f0a1d9a327c7850db9181e3c987888a571ecc29546038e5a1e422f7c72d0f0117b6396876c8b2f1cb43b045958e5a1d022c9c77f0f1d16463c6876a8b1f1e3437345058f5a14122afc7ad0e79155e3d686e88a5b1e6c301452b8f2a180a009c6890025141e34280128a0b1a0400945038cfa004a030c0d500a201821fdc05507f507ee0c981fa8a0318fc329426f810209ba259c6210cad12c63109002895f020481544ad8c424012236c0f11ff11036041840c813301f404c409580fa0252209c6230b210c263138308881f020c207440b8106104a11ec05d047909de040827684e302041384273810209ca204c0811fcd09d60408274880f189425644018cb2140a1ffc6590a090f6632c8500826b016c09a413b80b604ea09ec05b027901c602c8070812701f4049409180fa024204bc07d012d04de02d813687ab188c2cb43a38c46164a1cbc6230b290e2e31284b28713189425743838c4a12c2183c627060d0c2e313830a860b189c182436f8c4219421abc6210ca905ee03f817a82f301fc0bc417f80fe05fa1aac6590a0d01a61fc806886a701747ee432d800e3652188c0071b210b4e0038d8e8577001c6c4426d800e3612135c0071af908b60038d7e84570b2c8ad422798b609a2112c153039901868c6806083f701dc07c818302e106ee02d81a902aa04d20c0c63f0c9d059e15480db02cd05f6068805503da0a14811822482ef154c803416786da0b4a0b2c53d0a7e127428241398dfa1b42061c2b300aa06741a980c320e9048633086670709030e378879d0e5102ae1c58663070501a600486170c1601a40c082ba80d337ec0048069057a0da416480c50c26182c05582510bea0482055c009057a0da40dc840680d3002415e86170c160ca40da836500d20b7483f4069859200243058613015601a40be80c321e216c473f816517fe05ac51640c382fa0af4309860b049609440b385a91cfe089c7248e5d1b6e38cc75582ad0502167c88640ab81d6182c30b8329145200240da90b080d300243058617065206d48339099057a197432c861300d243c42d88e7f22be175471b8e111b4e395c0c285a30fda28542fc83fd087a27d2034c65d0012426415e860b0c2e0ca40da83650cb602ac6f88e071bee457c6cf8069087a38142af8549083a2ef413182dd14b102ae0049099057a182c30b8329036a0d9405580bb018638442ea8e308187196406184ef0fd220e40c28da704c60b743ff40c3817617d40bb40ab801242643e182c901d6182c30b8329036a419c15e807b0192110c0618e0f1c4238446d08055055a13bc2ea8e7f00d206ec70f8e1b015610741ca86b50806049e39687568187002416482bd0c16185c19481b5061a184c061825102ce04862d4822a81870af484c87c306ca13bc72481771b6e015403480cf20f902963d586ca8013002473b401ba0ea098c8104009801245b400d40099ce2006c00482c900f6058430b860b03020c9c0be865b0cbe0e141aa83ff014a464412081fb018607ec7318e150342014c06d836d219241c2061c07b0302434c11640a58036058430b860b03020c9c0be865b0012197c1c2835507fe01ec03f8357014a449c090907b018606440938e631c2a428406d836d20e202ac58886af04c61e746e286c3037d049e0c08dd71bbe036c83941218cb6197c1c4818106ae185c305832d024201ec0b0817d224e0d541ff840107fa08b483d80c3016204e47078e0d06220e5c86e86f50efe1a2c6df80f7024d04e60d0912703020d5c09c836f01b60db41369070827309ac09c83a306da43ec83843a39b5238a47278281007205ba1b7c3571c72371c71491ad03da42340df422d8302375c6ef8dd9032e036c1b6907104f209ec3768ddc8243001c32f865b1b1a36248b682a9071201ec0c080071b12450c6be8d8100a606841b68d7b01ee050483d81b31b2a113c05586ab0d5e1eac3ce86e10d8607440908123061a145c1aa41bf81ee05040904009800e00241228d8a82ef05dc72e4027804e0f520bac07f036617e2093c03d0025002600d916d001102961d18de0801339c400d807f0cb2002415c91b28013196c00d81810c2e182c196822d037e197c125838701d6049c11680eb030205640ba805902c205f40c0860b0c2a01c42668e770cb2002423b853706de02920bac07f0cb22e42052c1751cad00261aa800907fa02941888e370baa39320dfc01b0302185c305832d045a0afc1288166824f197c32d83870036060430b860b065a049c73b86130c2e08041aa805903020d5c0b0817d00fe197403d83ff08020ff47288de103420e8c052843d0876010c71e81f120ea1bd43bf86b30d161d7c1ec813f00e20ebc01580f5002606fc6df803d1c1906fe0df8e7887b31acc36380ab024203dc6df80dd1b9d0e8e1888e3c814b0294596435780a601546ed422d82c205f40c0807f000e) (ReplayFast.packedGroup 6 0x1cc41f87df0cee1efa3efc0b7004604f40398bb511751efe416834f118106ee0dd882f06962072039c081107e1efc05d80b9010601fc2fa80730fbe1f9c2e685cf1e9d1f9e03f8f588fbf209c1a788b680e702dc011813d107e01cc3df87f302d61f7c44c834f10451f7e041876d0a16207c1a78bc111491efe3f980b701720da43914775916a176c404472380fa01fc5cc469f9152175c45a431b97221a7a0b2c07f0fbe2074412816b038e3d12039c0b7004604f45ea883f017201cc3f4816506d202dc011813d17aa208c3ff8135111a01f418d8b9103b621a218dc07d00fe3c1476e88690312076c7a24165907e1fa4411863105da047405c80b700fa0d7c4248345177a0c5c5cf83350e421c6a039c0b7004604f43ff883f017201fc0b2835f00e61f7c40e816b105e0d2c7a94073804602dc09a813f00e606ee1a28be080e704740dd816b0c620bb4041807d00e6020403f8775066a3c147a68edd0e461c9401b81890d36194c5de8f45063621143df900f055a123475e84f310a60334031844f0a4641ba0ddc63105da1f9c3f0848d068a0c5c38d87210f2e3f7c2e887ee82cb02dc011813d0ffe20fc09a811d0172059433c81db0aba14541b48829037618c417687f9069e41543f5d0330f6d06ee03e807f02d606ec43c834f0d3f2e9c7a241bb82d6123427987770d02459445e4165816e008c09e87ff107e059440f807f004606ec05b813d0ffe1a7c0b5822d0fd6204403f80811e9601f476d833b0616189c107880104fa0e047a847eb8c620bb40b5811d17f2008c05b813d0ffe2f220b2c0b7004604f43ff883f0172207c1b481650d3f1a7c3f5416582d6227c5e48164902301fc3f5886d102205ac08a8f0297f30cd4819872297c30d3c4294bdd890a10f25ebc51b09e52f56041807f093a0ffa5e4c34f1783137c43c469f89be1f9a0b2c5430106002405d80b700fe3d142a381650d3d22361a788988d5700bc031918b0d551b1631882ed05fe1b1418b486990d2137c446481f903e137c4124bbd8c620bb41a29046976b18fc81b4a1f867a287a5d9c66707192e9e78281891db92e7e0c181851da92e667a98ee9030e3c725c8cee9030a3da20ffc12f092a13320fec1fd03fe187a5c4c53f0162120a5b9c0f3090506c60d8817896e318cc3374b6781de06ac0644b5b81de06b4064433186621e5a022c04500e12d562ef8d66969f16d464a4b4d9aca177c54947b18f621e7a59dc05b099d2cb620e808a965313bc2014b2384fa2c8a301c6030e012c8e04490df23052c6e2ea84048deb00fc37a4b1581020b0c0644b11894e139a35cc4a700c61ae408c4a918a0a1a52350c0530d41292613e81f12305291605a80b30be909ee15281ef04f609a2521c4550b3a0f72520c1af01fa04f251fc641206d025607280949457124c3994a29857a0da250fc2dd0719286e1078304942b19dc33449f58a1e0e0a4f1c49d0801272e1de902e938b0e0c4dfc619205d26d624b905c87af170c1b743cf879e00641eb49918c360e5a490c50b092e101a448c49707050cde1a58336911f0874182487f878e0e0a428c647064d20e61e08837892a0e22419c3c1071520c633c8558903701bc0af480d85ca0d3418b47ff892a101a177c2ef06110c1e19d83068fdb0f1c1cb47c3892609823d9c647025e0c9a3d7c647025e132a3d6c3c1205d1eae2b8802a87ef01bc1fb47a585860d923cec55f0eb51e6e2b8856f00551e6624b83d88f2b432c1b94793822a063a3c8c2e706711e3e0fa82708f1b0b741c24789891a13da3c2c2c314811e0e03d84510d151e0603e80e30191143628683fe8eff012c049476b9b7245241cd8ffc8dd303c4374469f8ed63d7a0dfc03700a6033c3be81bf218e1a7a3bec18901111dd67ae8f2f030e3bca2b0c043012513ee0d780fd02f105ee27d817a8ab71584330855a8edb1274284852f07b11dae0bc9079020a0f621cfc27b073d1d9e2bb861e8ec30a54334475780f20abc84d47558a2210ea1c0c38106fe19a23a8c49507051c5e306836e84531c5c114474f88921a2a3a6d18b01151d1e15f82e28e870b748a8430f80b60c3a3a0c0cd005e018a39ec2b122351ce628986688e6f0af40dc85f88e5b06e438e468f83de09a43478204802707342c780128e57125482e47298a9611a2393c39107b508ae0da805b045500460b1801107b91c76165900c8e2f44041f046a38d1a1a8a382c513080d1c0e2a581cc8dff048c80b80128dfb02cc05883648df700a41e946f98d16425a37bc68b215d1bd625381188de7048c8d481728d0f0c3434346f1a1d20192376c58d04b51bae16585f68dd3154c0f246e7804a03fc18382208dbf43a403146dd8326060c01880608db3039c21b80948da301e413d81ef044d1b3625d83da873f0a940f7870504d10e761cf839d0c3d1b2e0cf868a8d8b1c4c387468f8d1e1bea195c32b026d1b0e37d912307f50cae323832486470c8c308832a8d7f44041ee401b80aa006a113c2a5044d099e03a826682df01d40b7452580aa149235dc0cf2231121e24884868d6b01e48c346b381b211a2358c44910351abe03d91b08d5b01d46e041bf832a06fa33fc4470cfd1aae03a90e68d530ab48864007800e3fa2032c05100c9019e028806680c70144031417180ee05c2046c075011909a603c826882e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17946ab4dbb822a044446e4db789b231aa6dac4a10c3d36ce2eb8c289af70d2c3374a159af6057200fc01f017e09da310c621142936c61a58bd89b5f0b741504dad88ee15626d5c3bd072d36a62dc84129b4f175c6b24da58796368e10f83968cd73c74795866b1e4d36863d188049b3f124c8204d9d822204544694d9b84260e5a6ccc21307a9365610984129b27084c1504d91838e062a6c7c5bf0b5536366c38c589b17175c68d4d8989be134c640495189b225426c3c5d718a134360d381e49993175c6a84c5b8bae33da60ecb070bca2c32600c4df15a92e2626f84e1120d2d9e58285d716111ad606c86b480070aa40014757833a1d5a113c079044d209606d8c5a844b0354112477d88b62e2238ec07d0e391ba607c8c00811b00e404646dd8c4a2092358c5b519351abe15e8b668d5b00dc3be4687829a1b72196c0dd0d610c4622886ae85a700bc356423d836608f2136c1b31a1909ae2868cc8845b00dc60e400d836a0032034c34d209100860738092803b06b43744007803e02fc13b801d017a4184868805b00b209ac11680fb05a6008432c80c122920c44226806900ba09b41538007065a150425a819b001244cc8a1868706d112be16184ae90030cfc40044098cea2ed20bdc1b302f50b0616084089b0b01241104d8380ee01e43c84d8188c60b140644d7f8b8e12b26bec61d06510f7e1c883de9af7057c09d4d7981ce025a665cd791ac217746654d798bb2175c6604d6f8a1e101a6a3c6390c5e18d46b74d4381e603bc2ad4c93992e2d3c649471d80b2038438e456181c2158269fc497080117ce2ba802a8a7b03b41f58070847b117c27e853c83e707cc11e45f18be2031c2f9479d9e363ad41258f128077109401d80d3088e0e443ce87270e8a44542af875d074e1384234479d884a00ec06984d709b60e9c3ce84689a73135c26d84dd19e134ce02383e900e121f60f0882303bd21ae43e886b09b2219243ec4df09aa21f2698c48307dd2e9e5d3864c82c7168c0b14c5b8312316a689c5130705343627e83628d43065406d86a09a17188c4114cc980b6133c06080bd124214f2663c0bd015e077a65acfc71f8217547d14caf8346130c0914cab885614ec49083d098b70a140444c3b8dbe1b9260ec189019e022a600c037030e0462351c037019e1a8a5fcc61907052f86289875089a3017432185ac800f145406080bd00b60164010801d0c2a182c32c826b22fe418426884c3000e21ea046c285011917be29485ef0d912f7630c83968a4b07c429247b1855a43aa0ffc64703fd0aee3d8880480d3016403482ba97ab05240ca81d0979318c489f904080d3030402e8059004245fc034831097831c448204ba78a561e7a5cfc56d08252e6630c860d09991aee03b86ba8b5f1c4418145ab8b5e18342d54b918a261ffa351c1890d452c8e5918f47030e3b8a591c18903063b7a3b0c4390ec1264624a887f8a2621fa336c62b0cd9201e45385df100d23561a5905491830e5420148bd817a02bc09f81e7113d1a8e04586a3023122963488260913f016c02c889e901319044044885914a016c267805d1f763cec7c784c110aa22a431e88850b42171c7e248a98b8e0d5a452c0c1017a016c29f853d0c7e127426648a182923aea44fc89b113e3ad402d805902823aea44fc05b1136016475f489b9136051c0a68efa91373c340a18f32913322647ce8f9b0b3a3e7a44cc8991faa167c7eb48998b42168c7ec4895869a41241b8888d8d0a1eea3ecc71105fd1f063ec87c090f3264418246d3818202bc24242b5833606748234163856a058a35ac4690de21d72352c04301c201c20b8c73f0ea500361639138800b0e6c2064003865e09f400281710006003443c40058da642e48d386a50d6a00140444879854a2c8a434c0e301211bce0cd80fb0306050437948638bb22d62429cccb0bc22a32427c5d9198d2116078855c905f1764655482d8bb2252a414c5d913f11dbe3b787248fcb176465847c78f8e1f9446a811114051f96086811512ad1f1e48189a7021e2b9a3e0c7c10f9a04543e347d990521f6408887e49053043c086880e904f016c09b802301911dbe32984f2831b1dbc0c64825892a191c30f48238cf2407240fc1ab16291fa62b687e8878b0bcc18243b387660f140154027802a009a40ec34d06e520467c08f8b0baa3e4a404c67706dd1fe63fc8774900301f4040821d053d1fe603e808105ba083c14d47f7841e0c2a3f9cfa51dde09f47d547ef8c1e40da3f4c5b7205d1f9e05d80ad010601f45ee47df83b60e323dfc4770ac51ee6037815c8e473c3478181851da51956172810d05fd18ee32184cc8a1b143c3ff435f8f421c448bb43559dee3b3c0c28ef8837718ec81e416580fa020414f407382ca02e405b807303760da401180b7027a40ec39187f682cb06ec039883f004602dc09e80b906be05943df884f0fee0bb405b80ad010601fc3f38681066a05ac44a849d0eda14343ef835503ca228443187b90a2a071c32a854d08363dc23f3c07f0f761f7c44a816b1ea51f7e041807f093a0d54460851520911efe05d80b9016e02b45da86610cea2f5429e81e50bea1efc3f9816b11251efe041808100fe3d347ae8f5f1e8a3d842a385d51135059601180b7027a02b44168bb50cc219d45ea81e502ca208a0ddc83f0376) (ReplayFast.packedGroup 6 0x64c15a401b84ca006a0b1c5a30d7e058a774c1951d093b8e01a80629dbf143c2b14ed58846063a50dc33f14353b3e8178b5307653afe08a82609d7b415c757d03104c11e563ca864c9d5b0afc5ad4a2b945639d2755c06f1d5304bc0ad4ea79ae21764668443f80fa020c21f4ea582622e62751c131099936d66888db49d4304a41944e9f878e40ba74ec56d1999000e06880029d37429c34a4a538bb6294a741c5150ab9242e1a5890a9bfb15c4106841298eb37f463a8d369c6f3a0c6304d478c8e38da66bcd4719ad3a662728ca8981b302c26a8c0c914314bc4f142819efe3bbc1408fa49137226c4508ebe9d2f421c08c4e958a5e1572749c3b909320e0a5e1c5e10bb62f0a748c5fd0ce13a3e1a583349d1b116c29f4e8b868a2a922d6c60f0b5909ce15c8272835f06bc09b4e8983ea09d2743c1af01fa04d2742c0f702450b0e16182769b6f0ca419281b5026d1a4634882fc89db1c843cb84ed066935d66db83fe952f35d454b480d8c6e2032741cc07068a2e52740c4cf1b1139d61a5837286570cac1914e2d81f61a82679ce7519e52c4e1a58b129c5738b47154e7f8652040430f4d759aea098c6034db58c8e36d273dc4130c360c12738c2f105e600aa688c2f51a21349602e80bf1a491b6602586d89a230bdc015447f88b611fa49cc939126a1394637493989c6137c49c4cf397560d3c59f4ca59f66152c7b44c758a3a3442451ccf318e9225e1e2830505e200aa445c8a3112e145c445487790ee134c4454c91994a324463b4c178c3a0c9258cc34b069a2c62608cc171816137c6084c9189be3242722cdd71ce219ba4b7c34b0665249e1a2892692c739144b7851f12c539e64bb851712d939de5cd834f165d39d61a68e7186962c9a625cc410a36312a737c2f7064939b60d6853e9b4306ac1b2435f86be2012692c05b017a0d941914cd78c5a3492336cda10cd9258666b84d509c625823dcc12f0f7139ae26e895a99af254c26e8cd69cd331d449f84d719012946682898b09ae34aa471ca5109c6238a473ce6909aa138c4734e6994ca13744724a5394a2135452942fb85f612a253cc6430b5129be5378a7909ae23ba733c62b1ccb18bc6964e638c5618c45c94b078b6a2c1a51fc675147d398620c86b49cbf096c02282549cbb14540344d15869a0dc2405c88d0cdd11e62ef880a88e711e423980c892f325e426e8d149cb7136427289648be7136466d45738ae617ca118c575046139661da83829caf2af43958aba8413082410a802a9cab191411b85730b59394e2df85ac9ca3191c82c4e4f80de0fca726d03520952a362ef85d7151929f62ef85d714f9392e27184d512c536f61fe8fc08f4f1e9c38745bb9b7a35720c0c5bb0301383e70785db0bae2a1a724c51b0a3a343a723c069208a2b6a722c51b0a3a2582721c5e5151528ae51582fe9c83171c0c04e3f81e2079c71cc0c509050e8e10b83a29c6f127c30f4e0b88b236e23d3d03509e5181e22f840e8b4b1e9c30385a49bcf15b46f34231846216b251dc6450b5928de51b8a3a87a3005c01483d0898b131430f4bd7891a2f5a52cca591c1538d610c83d49c630edc1cb4cf399e624fa536cd010bb629b2679c4e1191d300667984e512bd2b46172863106292b2e5688c01159536de22f853e9b1338c46c48db718e938ce02c815c9c6331bc64784d518f138be31586310c5a2e322fac57104160e5a2d3c5ad0b4e08d42fa4e2d89ca136449b4e2b9272137463c4e299c523f442a58f749c53151c2a28f729c4f15c41004e25857209c2711c119210e0732710c3c71c3f0e6c2074a5f9ae6176c54a485390a617642ed8a5e9c3b41342794a939a8a176c53f4a8f9ae2176c5494a85950a2a3a70dc51f0cd929662ed85d914b1385e2d989c48fd30f043f44a838bb62a0a2dec5bd06dd38562de84b09c27137c6b84e11a2a20fc2448c50b1121102e1cd840a9c1f35842ef8a8c9c1b070c0c54e0b997217845404e0789b231f2702c34d06a1380e08681c11bd9380612285aa9bff19142ba861e9bfb147c28d8d1896a715c410584128e9717645a945938b261d2a6fdc5d7198937e60e38dec9bef043c4844df58f4204342d74a4b8bb6292a3d5c3d508260f2c3d54a6794ce37d42ef8cf49beb176c533ca670bae29aa666c6451bdd2c0e3168b028133012404c4cbf83b6157256dc2e505f92a162ec85db14c1297626a84df1a2928de2ed85d9146d280e2eb8a0294b7296c54285df0bba2972542ca850bc232fa547ca8f0bc2333252dc5d90bae176c52d4a3b9476178456d4df38092024a6f8c2cd0531313e2ee8c4e9bdf08dc2d64ded869a36fa6f5ccb71a9e177465c4cb78bb2175c65b4de98bae307a581c5b50c992b6656c85d91605354e82684a89a3b354c2698d1c9bcf190c2d34de58bae34524f9c5d70bb227ca6f1c5e516e1282e10982988743135450541058742041480991489bc3190c2d84daf867a36ba4f3c16b13cd377e06283668bf717ec3384621867a18826d3cda71ae137762eb8d669bb706f41b94dd9825e133a6ebc637069a19ba5d3c643098d15a62b4862d174d37561309051100936866d087b69ba712840154dcf89be32326e6c6190c1a131a6e5d041208a19ba6e3c3bd0fd137161d2902e9b8306bc83b4dbf8d2241026c9c2dd1b25326e2f28c9a9b7b)) (q (ReplayFast.packedGroup 6 0xe7a58ec39114852c4e223854b08dd0ad603c82b48d570334355490d88323c12485c0d908de4384031446ba26a11aa45ac00f07b522060eb855c90db242c48648679b7637dc4d6486186960d3458e484d894e24d2424c34d1625210e5b28bd3068a30c241dcbdb16de0d1461c47fb84120c223bac1c720ad1a7e34f87fb0ee920d611b825a8ff716cc42c821307aa0ef43f0426384c61fea3f0c8610bb222d21fec3fd09aa137c44043fd90ce136443642638fc221344248843106a098c041807d010201fc0438ee71db20ff40b5883a937f0f044df89f4887f144c1e3843e9eeb0f043a84f738a1e20ca446c88d00d10ad615782b498773da40a38f3694570b9c51542e38c820d5a05cc0b9015a0b8a591cb2318753dc628483fe9ebf19042d983569eb306140e6478d867a1e325fcc513078e2fe43f64dc3853e0a8400fc01f1b85368e1e68da29ea30a7c0728092901715c410687ec85d70d2c4058e7482130bac08482fe90570d2c4158e749be32c2c6f88d049bdf03a402246058c1218146f74f11960e2c12785c1ab10a1049607b81249e1318c489f8ada9e0f427c3b440a1814221ea637cc6f022a2792033c0a100cd3c0684f873a9dfb111c7f9887a9def10dc3bf4ee383423a1276dc0d91dc53b5e20e86b49da3075c29a855c8f2b18c43ca4e478b06391a75cc4df09c625ea756c4e3130939e608e815a9c47138c4b24df18222262a42dc03f10b5258e4b18e7912f936d61a28fdf06e2097c6f846fb802e1bea691cdb5005533fe2318eac98af19041b74c17825e13321d4c0f7032a388a1b1c50906c505c61c9840502e20ea23d7c4950f5d1bc61a782ed0665150660b85410de1305e0c486f089af348c4c384d719fd2e963078c169673315c5d2834f16713ade2608d969d6303340324803832e03744014e978a260e2a446c88d1039211642285589b6330dc6d88d2c987730ec76b4bd597aa3b4261dcf11030a3c1a5eacf01030a3c2a378cee103063b6a0b1c39103e211540b14541830e3d0a0e9c02f011105ee07d8122810b07f4138406180c2053c042400588be13f40024085819e150404280610946150c1b58e970de206f40af867903a61b9434686e90a1e15740bd8efd1d711bc62a1836b019e018401b8085029a30ec0e941cf88be0012030c1bd0a82057c28680850cf23ac40178061039e064c0cc8bd5035e3c220e7c679019e150404281bd02be3ac4017836b0a86073c37886e480c30dac75b81bd0cf23bf40bd8ef702a6064c0304eb7832a051c0304eb18a1a06f47a88efd1d623ada7a8c50f0ab93ac675881490982233a77ec50d0a1e06dc759c407093604da5eac199032a3bf21eec4eb06c505ee287855d02f6101a0e8cc3b03a10d561ca844d07b902166b781bd019e15040af850d03120614042867906d6143c2a1849b0aba05ec759802f02a6018c34c858f17aa07441aa8191026d3d3e080813c9e9b116470f4edf8cf23b7a7a5c2ed06693d1e0db813a9e8b162c77c4e9781ee06540a08189006e3a5c0e845418a1e1ffc2a042d5854a0b52797c4370ac115062878679037a3cbc33c850f0ac6157422d8159124206dc2a04f3b845a3c52799c42b09013cbe01685629153190445441e781d206a40f3470381ba1c0a0d7c0fd035d3cb607481e68b27164c2f54da98ada36a278bc6a504a51a3e2e8868e8fb304443ec4f0f825e0572782c44508d53be602682209d3718fc1ab4717842e3a6c18286630e2e104a74dc61b0825103622f840c9c67187430884ca94df239c537477b8a5205cc853877a9ba30d740554d3f89421332698c0df089241c25e0d011098d2dc633a836e917f168c2cf8fbc8fd718dc3f59048917b07840ef8511070122c60288dd0911700c407c818301aa05cc74d80629113068c25e8e84910b114c39348838d82421408d487b889a0e541ed487781f2064c0b9426d81fa09b235cc0310d71216e1c884a7074d21060738459085a024c00c840c905721ec39848218a1634fa347c57f0d1d203e31a87eb06a107a60f4889d00b601640ad880f1042136c3ea882b1109208602d805902b622243e790370cee22f2407c05b00b2056c26c84e50f9d1fd65e087b483d3203c05f80bd0fea19041b3863f110a210444e854700b601640f48157124220ac43b87c109b62084787480f913a203c26c885b0fea07a444e880f09ca137c441826b0f99220e02d8e3290d741141304847911a39d2410c847069a208240cc45503da058a3fac7f510d6206243dc72110e921ae44e84d910b5217608a904090b7215430780c1015e0164435905d10ba34c442a83c110b521d6173833490b717744414841913a222c28e851b10f520ae3eb851d0f9d20663fa889d101e22146bf88550a3a216a407c7f51112227406080bd00b614fc4078fbb09823cea407c8bf0a3a22223fac26b0c7e22743fa881909be203a3fac89d0fea20ac02d805902b6137c3e6482b913a13943fac63f10ea18fc323864311621fd408a882b117e02fc05e805d10820da4130834f0e1e3c5c7968fe50b462dc2779c61b0c1a0ca2762cec10b463b12548ca9100c93ba604982a09cab0cfc8274d93867a364a6d6c5111b59209601b88249b2f050477448a18b7e395238ec1b90e390236068808c8d5b033c35646df8a12228235fc1450dbd0ad60298d9684cb) (ReplayFast.packedGroup 6 0xbb47f38068936f199c1eb83450ce6132428a8921096a09e44db80690f6a1edc3dd87110d361a1481649b79a0e28cc0e381151b7d19ce19f83d70ce6199c81d8b0d202226a2339c667207a2bfa1ebc33f1542248481990450cc619cc58b84df07ae2c9a339c92120664114331867316ca137c1eb8b948ce70cf459e8921208a0d2c173849d0cce26dc4dc81c7022a20ac1b981610e621cbc20087211fca14545af8673066526de1a582e705fe28ac38781c71fca1c7c19a833302c2100428a89b70ce7173c33950458cce2dfc81ec52f099140ce19f833d0cce09e48198ddd9bba35ca819cd8d206640ee28a84c8a06712d481987b50f6e1eec388869b0d0a2d9c818902d85ca0d34406889506e640b417f90379b2e036c15386c7a2161b1a819c06920632e142eb8b8e99ab175c4c44cbd931230962eb897e978f199c3ff4b1f95be27ec5e38c25197a2c7c66a42b385660abc7c04d0592423412811c97b125e071c46c501f8c221332682d0231a0a198c1ebc63f07ad34162ec901f1a0a2ffa80fc33f16162ba426f8aff1d2b1b7c297901e9a0b176419e86670cc640c45188d0518ba04546bb8a2b037a071c74a8d5aa0630cf468084df13c614542978c491446357408a886b90d62352815c1831ce92c7e0e38a2a926324c458f50238cc6177449089e30a5e408667b8d5109be2ed46b2501f89f6133a4f1c667099312744f184fb0991372e1a588748f633d2c199817b21161ec258dc34f1b9505fe58d83fe8207040c0bf501d98ea35320cdc19303351e66285879894930a9c524488b8326222a589c0dd162518162df86049e8b076c0af45ad8c3216b2001c19d0005230622688c088bb03cc22e4cbf8cf232fa77bc4470e4d086e19f821a8e8f03cc3a34e598a2639620fcc1f91e893ac60178eb083cf05540f34889828a2222442c4bb110921de0c1887699af192c66b47178b861c5a73fc0e71ded39a6287838a9bff0bdc73f46e7802a1b9a66bc62b19ad24d649a8e688f7f14443df44ff85ea37fa082c4ff020917be2f78e8483e707cc12d4f5981c61dfa0cdc0cf1eb105ee0cd817a83a709f40e9437d86f20df43344d7d8c1e35f221dc51108ee0ef421d453f835a14fa809c5e30cd940460e3888ca01b170c1ab4e358b8a38d2803c3bd1b3317146cc50058b8a3f02801c21317f13ffe0e08e749ff308dc1914ff59b8e324c51b4799912224e43cc4cbf8a1e32fa761c16b06963e7a505c33d05ba282a6b8c1150315338e6a5816b146531ae6a6816b146930ee6b585e51ae1121661d8ec288bb1174242496d986204544ee493799c6138c4b64935926a13742718c6a926b24d426a89369fe70b9c1804ff18b8620227f6cf631e6a051c760432f9f020cbc7c24feb8c2240da7f4c16b1e951c6638c831485f71a0c17d87969fcf1fac3da87bb0e221c8434282611cea1bcc74745a999e616a21a8c34b06a13f76170838c9fb306540e64fd7829e1c0a7eac14f0de9222e0a6888a9fa3043408889d08c73159c31c852c917b03bc45e4fc1877a0f527ddc5b50c5a45027cfd0550f6a1c843b8905a963705e40bf81b307b111462288b1a9f3b038c04b40a38e8a1a541ed80a300c530661a2834f18311ae607c86b89653113c5944b3996720c8a3fdc50f080e187424c849b0ff53e6e2ee85d91ac53b663cd821d072d21e610e86671db221e27a6c643046e41640978f338c3a1332598cb1916613b3e63a8d5e9c6b3b3c5a9879b076638d244bc33f112d344e1e48d129e0b0cec1854d8f846e363a768c6630cce3b4277dc62b1a95223e19f888e9a73043c08889a49a333464087811113513466503810d15d1338667089ff021a2b8a670c10f0222268a66ccd3919c2138c2728cd899c334e46708d189dcf11dc7fe4ce19a7213846704ebb9966177469e4e4b8a2e34b24aacd351c92352a4a2c945131525464a88efb02a23aea4a8c14b028a3ad24a2c9451c9625524a2c4df12a1250e4a1894509be253229fd01b0a7d0c9e307861d064d149615685249db30ee41e688969c6f45a41b24e0187763a5a3d6c60d0f5937de822904894e7176c53946f1862e12f482441398de24594134813902e536ee0dc853e8437086c1824cf38c3618341924c93842636a248bc449034a1a2a205c431081521b64368917069a0d3c48c474f81ba1d3a629c33b209d2c6e1c98b1a8d63324c3588ca0987300d40324bfd88b20f947994011854e111c2d086030eba44548918010890312042888484971b03cc5c642c5858a09da5fbc5970c052e8e870860297431514224890a966f066459b4b8d857e456a5c3c0d502a6018a1f0c2511c01019e2ce806707c122c606c88b0861f03bc1874b39848a02aa59bc4491fe12cd60db813680cb0364032460381be11ba2f5c2b104d2180c2f5452580f2149249cc42b1e99228e49c88a291a7233446984df11b51c8e2a0872296432ce45fe834517192c7e5c38c53068a2fda498c931166e0d3c5d14931869a0d2c58f492796720d341a58b20922f21b4493893083e707cc12e486d90da245a530ccf31c6d28e659a834f1741275626f8ac309be04544ea4993985e276c08a8ac6931f177453048e590ce257a46fcd1110a1230e46188df132604444c748df821a043c51c48c391ca230c08a88de97b715047864b6f86da150478d439f81b6))) (q (q (ReplayFast.packedGroup 6 0x1c3c38a85b30a5619442b2857b095237144984117867e1434339401380720cfc001833d07ae102459286630cce0c7c1a583350a2a045c009886b13762ddc0b582c71b95004e1a581170a8614340094117953a26645e98aa28027004c08a833716c6060c4f1401385ce0d2c4d887dd0fb626ec4d7862b11aa138c246810b022e1ed43db87bb0d4e1c4439087710d0a0bf42788e7523020e6400943358cc6199c2ae81bd066a143455089b9066f04545ae816b10550cd61a58a2b153a2664551816b20ae18ac36b8fe50e3e19bc19b85cf16110c7e5bc89bd154a0c7c0b582e704c21c3c38a90350e3e193c19a818b037a157428a84f3091a1434421431f8a1a2b7a18dc2ed0e221c8417f8f4b02d6143414642c78e4a1a0432987bb0bf613ca14dc33d000602f41b080af00b6016419f86670cca197c286815b0f8221f444f886d1e390a5e0b58ce9022a2bea148c37321962012001c33d00063b440978647058d0a36675811515f9071619e9185053506162ec8adc82d30d2c51583730e621cbc34b8fe520aa008657d90571355000e001803907ae0cfc19e86670cc6058c2868169030a008428a81c511ba28242718a34838b07144bb895f0d1e24220e2c1c1038a138c6a687c3161d07165768b9519d5061619f886711ca28240868aec82d30cfc1eb80390006058c28681691be2061428a834b20aa1eec3428e75029e23644a981831f3d061619e86670cc600820b4c00300720cfc19e83d702c61434333866302d21454010c55d063e04cc010416986960a340b481c509c606144d0416995f626ac48381c102d10a36435828d12ba236c4ba816b091a1dbc6e5428d90d628ac0e08a30838b23145e988fe830b0d2c0e0816915f6211c82a4169869605ac82b86d71fca1c7c4c941638cc62ed2001c663176a000a088cbff021f17645e24003907e199c33180030a6a04cc2ae80219c663c2a001c50d0cc6199c19e87b3063e14cc1eb907900720cfc332865f04f204440878f0300063ad402880210ac63c9443e80d90dfa038c0778f1d1da63c6c0ce82a9005e2af43b58f228043014403b833f0222043c2a98f0d038a07040c2891f1da605a44208291052e39fc7918f191e263c7c1c981ef00822a42001c33f07ae41e40878f03067a198c333831f1a4a14cc3fa856301da032400180431da6061478640038cce198c2b180ed005a017c19f80390a7a01c423b823305b20084422825504060a34001831b045615045ea8b231e3e3c640b18f2a8223231c4e084e31391000e0888f431eca3d9c5ed80031dc104461b68b6f0f3a04444cd431b9ed23c7418d8111029e2312422c647164d1fd633386650cbe03a443e47b38c8e0cf4768812f058f3ccc163436580b2056a163c7b31ca20b1c1b243338bba308a01cc50d00710abe77d905280730cf461680390cce198c2ae833d06660cf419f83d7007230fc33386630aba06f415789cd172e2aec3e1c16b022a26da157c0390cc636b4267812f0256133c0398b3b1c6a332a01cc3d7067e0cf4331851500720abc4968c2709c61e9e6208e41181d0abe33182af17362afc4e8892b02d60b9c086884505fe302c0de870f0e2a1efc81a864f18363b5427a42af8cc60abc4648e4113990abe33182af1232138c5d587939c822e5a157c48d055d00e619e8c5f067a0f5c61f8039025e191c3c9848909991e4e5d4833f0cc62ed428a833d0f2630bc55f89d10c560b9c0b584f30ee61ddc35386810f221744615479397520cfc19e851513b20abe562816b055d00e61eb8515067e0cf44b6840900711a3e0b5848d0f4e0982180c16b091a305a01cc33f067a09e45d489d906022ccc01c8b2e86030d3c1808c2f17a6309a180c637069e00e45608671022a1fd2157c4f3022a1f0c3b94039891a05ac27987730eee124c32b868122ca2a9c3c88875167e0b9c08a8793055e18ac18086a700721a3a4b6cb4113ba2eb45648c43186225b4246816b09e6367c3b94c178ede3d2a5d4c33d17512f4e0b58f9e972b05ac4224b65811e0efc7734b27899a0c9c1638d7c963f0cfc3394adf954a26f408a8b64958f081c108802a92a733844a9811511fd043e087811111e5043e086810f15590cce199831e957b109c222816e908b062c36d86d7092640d470e431f908a0c7a199c1a9099d05b60de8e828027036c19a833302da07bc00948c993a2276c27188c895733a2c55c4aa7954e459454c47a589261e924f1c8d522fa372a4c9ce911d1d1e964c98261158d0a6e3d2829a939f0d147a54943838e39d21ebc3d7157a22a456f89e30a5e0f5c32389211a0a127419f833d182e250c4e784e31d312b7e55e89e30a5e2484331900715bd2af61eb8647093a305c55e4adfa042175c6808e131ab12af64f1852f1242198c5da88a293f7175c66749cf93f632b456f8115163d271e22b85ee936f3abc6b844c98b863652263cbd309be301a088c4c71382044446344c7822a043448d43d792420cfc19e83d7098e2ea4333903d099219ce5e789c7022a2ad2264cbed180a271c6fc8ab4898f0f5c19e86671242341419f867318be131c1a78c1b157a273c26481150a2a37dc13044c7a066401c490833d0cce19cc1eb8c5f069e40f4176849d182218fc26384cd0a2a04743f546738cce0f5c33984b509d6132428a8b170a5e26dc6ae4b17868a) (ReplayFast.packedGroup 6 0x199c3ff80130042046408b82610e2a193c09c83d702da1dd40b4416d8272137c503416989be0984388873113fe250c675411782720cf408b84df182a30b4009802102320f5c39582610e2a193c3879035067a0ccc4eb8c3d183e05ac82b818f0a8e108c27a411787ae0cf409c80130232008433381171eea305208bc4df04c21c3c38f903505ce309c4e8816b022d04e6001833d1892004c010811904c21c3c38f800307ae288c09c816b1a6904e66e58d5c8233000c5f68bc709be2f3a054c72b199501a64248bb8807317745e2401380060cfc33380131562137c5568aa90e563dd455585dd1565004e19f800315fe00e403483d7067e0cf4325802100262b040e380a9023214540b48afc823312543d78a9d068a2ef43ca8373023a16cc39984cb159e1e8c32187ad15ee2c0c57a40a987ae0cfc00980030231004e01c806900060f5c19f833d0042004c0e380a909be2afa054c33d067e0084001806900720f5c00980a9038e04e40ff8a99069e2b2209cc33d067e01a45e98ac88153071c09c401382d6415c36b86570c9e40d43c3873509be004c55f80a90273146c56440a989ea153420d8e56802705ac4a1837306ee0d141a4834700261454054401380261ebc55240a989ea153403d841b088a037c40986f6807301a400183d7067e0cf4010803911e623fc48088f502d6364432787351286242201cc03900d2000c1eb833f067a00842728ac315e6070482b864f0e6a39d4580406980060cfc33389a509be26744d0872b1eea02a2010cbc700060cfc034864b159605b419f800300d22f1c010813909ca23ea0b6c33f000601a45e380210272192c5c4413995ca34e448040219d56008208ccaf309be2b8a009caed0696004c5e9402180d2008419f8bc71536000c26f8a9e8153269c2ee899e80d3199c3ff8003067a01a4010864b1fa202a4597892b1d56304208bc3390232045c27a41198ba630aa08bc51b186102a619e806900060cfc4ea40698152008433387ff022a2d8405480690cce1ffc08a810d1d56256a089c5b7173d03464178d008153199c3ff8069004202a426f84e5135e3aac46640a98006199c3ff8069004226cc5008eab1b3901a633387ff000631bc32580030cce1ffc1eb806909be277c63681c702d620ac64840698cce1ffc58f4039867e2ad2010c6670ffe0cfc3398003067a008419f86670ffe27546164021868a0bb43188003096a0cfc33382790ffe00843908fdf1e9600e41b98bbd0e661cbc0a2817b0d361b0418a90ff055a07c413485d10a5612941eb8a0702d6339a01cc2ed0c620d1401087211e96099407c8fdf0e22192c0a7818311a600e418b869b0e660dc406d82a505a21c1c384868d0b1e073426f89a1023200f456d40398306053c0de80f900f21c44029811d1b2e1bcc0ab86c1210a155c03786f515962b6c01e81ef040a141408c857f09220bea010c34505da18c438d8731062a0c5c1b9903706e1004e572851b15c5000e1eb84b5067e0cf413c85430072000c2048013022e0bb41a280210a1a01a4318811302da0cd4388872115b63f7c7a581ef01f20994068816f162e1dec4ff80a9094a129c17d85d1027105be1a283350e423d2c07c871115b63f7c0f7803d0c620bb41468297111a05bc27642978cce198c0de814f0aba046428a86b70fd6431c6cb428d868a0cd43888adb0e423f7c0f786310cce198c24684a705f617440b781bd0aba14541cf889482df1744318834505d61e5444684570b3617aa0b6c50d00d20d141b0816d1412219c768907919c63d4a0b6c4b50a1a044c318834506360a3438d87310f4205ac56883710c9a410c11182cd0b66080c12a4113868a199c3318113135a2bf4576816b06023d2c28a87210aba1cc46ed41138c620d142a183350e423f7c7a580d11342268c24683310ba22c22068c2ed0c6209940b5818319c20bac44689c7177901a628683450cc6199c1b084b51be23b4483c8069161e2bec4d5881715d618dc089816b0602129c8b285150a4614847ad86810e4215642ae853b1cfe1eec39881bd1eba3b74722837508460344155816e80d301a46848115146901a66f8813f068a0bb431b80691cea20ac175888d0e620a5c50c84ed0b9628ba034c34505da150c0de855d0a2a01a444a87eb0f6a036c0ca8d970e42433c7a586e5052e0732010c0130072045c1a282ed0cc6199c001840907ae12d419f829b00420bfc38787111fca1c4c38f87311fbe3d2c6c18c6b0c6e28ac7228069101a460422b82b1029238b2010cb0f15f626ac0b591650e4a1a0432787bb004205b4034429b802600e408b834507ae198c3338409053612d419f8279058e0c7c17e8b0d066a1c847a582a3037a05a45de8515023a133a151c69f068a0bb425a855d0ac6145429a847502d222543f582a301b60524363817a866b199c33187310f6a0dcc0b688d4863f18c41a287950c9a06f43d0879f0aba1c847f285151e9623544d6816b15f90bf613c84b50072004c08b82c7067e2b4a163c631068a0bb436282ff0e1e1c44389871f0e622b447a5837306e20a9c13280fb0292036c3638122822f143401c80130cc6199c19f8409067a000c08b831f07ae0b1c17e431f980e2adc6f69041037a1c3c2ae8fe51cb90bf619e800306c2045c78e42c78c620d3455c884317d20b94246904120a6)) (q (ReplayFast.packedGroup 6 0x47e1ad82db023d15960f48d6e8ab3077417080aa8a6314242b1855d0a6209aa11dc35b0476106c055452f89ba13544ab44f783b6206a20dc6450835120645082370c8a1a7c2d9806f106a09641d4851b02be3fdc20dc2bd057e16a21d4c2f71d410bae2d98ccc858f13c451d428d9bfe36da10ac21505dd063e1118d5109ca25fc0ff818e84473544102c4df19ed063e26c8d1a831707747ee414182820ea20b7c18b00c2063a08fc1db01550476297820480b301646504103823e203a02cc059023a040c5db8ca31692325456989eb02de0d3c0b58583208505be4908c86823b016420d8b49176e040c651834f0d621a7c2d982ed0c62016460a82c702de22341758bbd044614542f1811d097a0a3463f42c78a320b1a081cb49176e01640818ca313d6201415d87a10a2a1c847a5816102d62084643406985ba3c5c6d74059994231cc5db805919462d24176834f09022b4c5a789eb022a410427184d50d8a1c3c389871f00d112065db805919462d24176862b13d62b4c08a9052867719e43ef40698f622b4202ccca118e6016426a8dcf1d2a31fa02ccca100d22edc6518b4918e60d3c19d84e3190e27ac6e7893d17a619e40ed8059071a14545148d430aba156c062848082070d3c651406989ee2edc0348361017e083c50d8f790206160c7a989e7190913de650806909ee1e843908b49176e321c7f489ea89ef19344028631169501a60348b2b00d230645cb406980d20d144248b4a831b063427b455783d2101a083c1071a2600aa2a6c2d905be03222a0c1a9027514ae56a88f709ba2b32291cc971276137463d4521927a13946464329891a0ca2208c61919990ce61708410800f001c19c4081800e020219bc007066d0c6e003831a8a37001c5634519800e1fea282c00710f113d6003889689e7001c76c44f1800e15ca276c0071c11133e0038b8c893f001c46f449d800e1e6a208c0070821124e0038cfe8923001c7384473800e11ca246c0071a210826003820888f3001c3d543b3800e0eca23ac007103d11be0038b5a8847001c58a441f800e1aba1f2c0070f010f5e003872c870b001c39b4175800e05d21b2c0070bf1032600380c884d7001c23a402b800e00aa0f4c0071fc104e62eb8c9c822f070408688a4818319f431c40bf992a02f62ef8a56815f04e408b405d8d862922003c857000e35fc2464007800e176c459400787ae001c24682dd08de1f1202dc21d1cf5016619d867903b60e1a003c4f31172001c05f805904d607a428784ed07ca0e2a02cc00700b601641b289510f82108c23c4007817e0174246833b0cf20e3400386270aa1017605f80c1017a02bc44e805d0da60f5c24181e10e56124202ec05900ba094c10b849309ea107a05fc49d09e2123433c833b017e02f41c28c5306d1127627888b9099e01641f783f50b8a127c2e28493113a137c24e44f5913a137c43844f380ba016412d44f1902a22e4267805d00b2096c12985c50b7e080c453883d115e0b9c7dd44ed8a1a01642468f450f96137442a44d18c3a407a267c05b00b2056c02d805912a21f2a248c05b00b2226c24887d4899b04348294493891a017402c82dd092511e623c87cf09aa1f32265c44707b5131e275817289533f4c7cc85a11f9d0cce1998f40893f0eec45385dd10bd027e04f8062893b1ff42ef886e8927083c129448d891a0f5c3e9449189b21f3a211cb3b0a2a016c5cc836500ba1f5c7908f1508461f442d185a10cd9123602d8059113604fc663447989c61374432446f80b601644a844578ace1692211c05d09a237842d9901288370c1c78287f905460bcc20d88070411107e23c88aa88370c1c30e8e5919950f5e02c805b02b50eae1e3851313890e662e083c106de19844e243758c7e40321b6c7550ac10d26331855c810f021c7694347915a175c45b43378c8e13345cc86150c3a0cda19ccfe107050cde6a38d22866b33644a24333897a13047e5433180ae115488b431f894e00fc1d5429da3220a7218dc63b093e374a18ac82914590c0601b818716590ad6225846e8343068415a42fd8b86315a168c4390efd0b1e60a89eb038e3232151c33f0fed0a6e26a8e6a852f1184207428da01229e2040c0811b0109a603b86ca84cb00cc35a42278c4a1ce2102c49d099507c613e822682e3346446c8115120905b61b08fb282c701e4152911a827312d47158c8f09b624fa08ccc3b1aed045e7158c80808312ec25e8f3e8043008466185e1151100862ef898e8007058c0098a310006004c1eb8163027205b40208bef0cce008469b816b022a3afc38787150e3e193c08c404187ae058c0098d4902c6004c020816b180501060b68117022a128c09c81c700260f5c0b18d710db61b5c2498765206a1c7c0b88bd7098e3fcc020879082e33afc5f341178272071c00983d702c62f1c6748bd102d6004c0b1813917a2045c0b6416f8e320dca09cc003067a31241eb833d0026198c3d38013067a3174331833d027214046164139867a05b433181390c7e0dbc3c9816f0b8e27320b7c16b0f863afc2a38e4d0e1d04e6251801300060f5c19f833d1756276c0b5813920961e943b9416d8cc62ed419f8013161505a60d990788273312c6304041891a412c3c484a90a32174c20f8587008205c208ccdcb1b22357a08bc82b1a1100863ff8cf08027) (q (ReplayFast.packedGroup 6 0x383c009c059015204ac00940a980b217ec054433b96d21374488431b96da137448a416f867a0b7419d40a980260164054812b9b3239fc6c940a980b204ac054812b00b238043be87991c1605bc111ccbb0bb235620b7c4d91a4e32c46968d0f1c9236f2095cccb1fc6016411184130b6a05bc321869f0b66393c11883af077e00ac095831a8c7f088c2eb863b9a02137c6ac463999ee135468d463795fe169e26f8ae88027169c009805908ee380402c900702de16d411140138026016466585f387823662009c6150026169c05e85b31996188c1098d950c2637342f9845b0a9e2dca313cbcf10860d2c73b461581a213542fcccb10bb2349a2d3c5a700b238042fc460985ca2c922d3cc9300b2169c2fdc4771995169e02c864b0b6619ec2fc84711fc6004c32185a70c26182433484351c9e104a2fccc9319950ec601583b1000d17ce12a83530531081e00b82071dd117ae4938b20842b297410a447999ea137c6a743a999f6138c4c1405b867e016a02cc0bd0c9616cc1d480590a42084c23c83d4875302f432585b30a42016463982131b2a02f4325805909aa138c49e8481075231fc0958b9882df05bc67e45d38bb22d0a2e8c5d1149e176452a45d18bb6178463345cb99c630122d6c64b00b111e61e38480866f213c6b4420b894210420ffc3c10a1e385a05ec20b017a0cdc0ff84790b6604fc4df823a8417082c23cc337017a20e423c45819b32214a23cc479193912062cd8c9c88f30cdc05e89910b3507fe19b80bd0d3e16cc0ff8479078212044b484d912f613de4fa83d50932126c27b44818782393a23cc1ff041716042f88337017a1a7c23c8c9d18fe328c2f2820b079a13647df8c8d0b423e4c1178564841731fc19b80bd0d3e120410c820b03d213644fa8c8c88f3160419b80bd1ad211e41e3884e88f3160405e8481042611e20ffc337017a20e419b81ff1279169658485db1479160e2f08cd2866f16942c1833709ba337a2d2c4e30b070cdc05e85b30b0616b463985a501a116b605e85b309aa31fc69387e50b4b401c1de847707e201bc2be459b8bb231a22c1c3371fc5160605e85b31d390cde05e83370426160219bc0bd066e16cc2c184e318e63f040684583931224f42ec8fc11295160619b8a6d09c615f64c485db11d90f261e48adc8af7252c2ec89888a5f248c2718bce88273ae467784e512b50cde09780bd0c461a7c209821904160cda290cc9d0bb6295a209c12f017a16cc5cc841289ef0864105802a891f128475144818b660f5223ccd690bb62a2a20dc0b3018e120a1d0c3a1140110463238ea28793176458443a98d3e16cc1ea83b708f10bae05a80c503c90b1e2978e2319b5095e12b8cdd09ba256212bc4e309aa259a027c3c3009d08562f98cec83f3000c14f41d78a2607a41e4838a831f138c47b417f82fe23ec26e8ae082ff135427188fc823f24dc26a84dd12bd02f6325818f017a047c358817f0b6a192c0fc85b503ae3ab20bfc11f031e02f432586b10b6a192c0bf81f999fa1cac20d417f8b6a05be26f8d56823f02f408f8f4d04ae24f4271850d18e5047e05e82571e9a148205ec18f0b6a192c0fc80bd0d62348408f857b0b6a13744c2411f831e02f42da8c550c961ac40fc869f023e33f428c8b0717f616d46908e670c9605bc6a0848f0afa1ed42cd8d6c82df26d420d411f817a063c2da84d51a4102f60c7811f05d6137405e811f031e241472a85df11d902f608f81f9031e05bc27b8ad31caa02f20b7c2370c8a0ea434f85b309022b4c10a82c6823f160c0c781f90822047c63f8bd909ee25a408682610e2a193c29886250a1e2484687816b02de177c2c08e73104629da08fc11f0b52137408f818f1cce248c14d892112e6123c2be85ad1319047e20881f90cf2160c11b8645031e16cc1d4811f09ee328c5db85a502fe321c28f8bd3017a0d0c3c644118b06104463f8c37090225a408681c109c6337c4908d0f1d7a2f622d4c4dd127910460fc841105361374490892f12e616a449145ad8f6a386c2f18d8e8b53123c0c78e670afa1ed44c6859b8a3e2352208c5b30902135463984111add160e508859b0b0607e427b89ea8b0728442c1859b89ba23622bec71105ce45dc2be87968b0712044f541f9831e16d40fc8d5709b2348220dc5dd204907e60fc8c8d09b231fa0fcc1f904750bae5788e550bbe29da104c4d515d107e6322869f0b6608dc450806f075220d412c841b0a3607e47fb815e83f3228434f8645046e0ea42d9806f04b2146c104883505d633cc0fc835d1b1e133c1f8453199be138c4b4423b8476345c26e897a8477139426c8968831f192c0c7823b0a621ac40eb850d0ae733dc271897e83af16cc097806f1e1e076c0eb857304660c8c8c2825a8ae71a7c2d985728a6314c464a413182620cda298c23b04af191c34f85b3046e22846668d8f04623a946e6802b22ba01ac15f83f3009a095a11dcd1b0a62289c0c7823b0c961ac42bd8c511a36359c2cd8d1b09aa248467b453189ba25fa11dc23b0a1325fc26e8d1a8477160c0c781db17ea16cc11d8d1b144e1a7c6b38531192905fe28485ad02fd169683485aa8a63076c33c87bf0a62330469e851f17a617841a18a87067a0e1a2cdcd3d0a3e3b0c5fa4583890232522bdc69f0b66076c037815d025a047c2b9c26b207d) (ReplayFast.packedGroup 6 0x98c28c40bf817e3f6a089c5051002087410d888f1d260f3424840bf9b1a044c3298801043a223c30d82f3017d044e0898fda83ff274c26a89d08227004c08981c1958a18c432687a10e2227640c7c85d1859044e08983bf0b8a0eaa089c1131c020efa089c5d7188a137c61440bf85e20ecc1cb405980b202fc48984dd09c613945b58b4716be2df4395850f16ae3dd42ee8b82817f01644c480590026138c05f8c2b140a07043ca834d1a0502fe05f84e500b218c4009818f0c9a1ea4342811303fe27a414f8c9e83ff143c31880130c9a1ea4342872b1eea11042ee8a25053e358a089c631002619343d087111442322c32a872b161232e452c85dd0226353a0c7c0591826311c395850f18423dd462740bf89ba01643188013186a19343d48685141e070440e8d2880b301640ff8059017e063c18b89910bb2243a18bc0590635063e02c84f3017f01640ff84e500b202fc18d8991031e143c7ba85d2831f26442ec8b50817f016405f86510e56175c3a540bf8bae0cea02cc4cd017e01643188013062e19343cf8fe50a46063c2ed88e311e2375c2f185e50b6e23aa0c7c059099a063a291c0bf00b2192c2ed8a6e862f0c5c266c0bf00b218c400984e3099a19343cf8fe50a56148c2ed852e8a57138c295452f91c629c46eb85e50bc616dc534452b89ba176c532452380b202fc2718a66899b138c05f8059149502fe02c80bf0af90c5e02c85db11c1063e2ed85d711d102fe02c84dd09ca02fc0c7850f062e26447ba85d0862f016426e85db14ed063e539899114b102fe02c80bf09ba362a05fc0bf0e56296a02cc6310026016419f818f062e0874266864d0f421ea439086851b6a248a266c18f125d129646684d5119d0c5e612818f80b212940c784e30026133418b86310c9a1ea434289c103821e5440e8842899b087429785d9200a306a252c013094a18c432687a90d0a063c2718a03038220742eb8cfa894b063c2718db2831f0164009818f062e12940898bb6894b16b43188013031e19343d48685094a07042ec881d099a1cac6fd44cd894a063c31880130c9a1ea434281c1103a13742eb8d1e894b1374252872b13e512962eb8a0c831f01640c7821d17f2044c31a418f8b5a17640c7872b1bd1063e26e863a822708741e0821a80b3004c26680590a46044c47d85d90bae063c47c90071205044e318864d0f421c441728f092082080c2eb87c7022621744ad41139196233408984a50ad2235a291c50f0a1a0e2c2eb85231ee60f1c2ec89328a47192c2ec85231c02251a02cc4cd0c9618c4009864d0f421c4402c88d312b62174347405980b2144c41644cd802614ac26684e30c6219343d486850be626840e0881d15d917ce27186310c9a1e7c38987a10e220b948298655028a203450444cd89c618c455f84cd13a114ae33784dd0c62004c325864d0f421c4431f850d0be614ac32a89e08c7f004c28686310c9a1e8438885d70c7d19be27284e30c62004c3378a01099a2b92337c4e50c62004c32687a10e2219bc33985130bb22b5c32a89f08cdf13943378513196d133617284cc8d1f137c480405987161ffc71585d70782016218bc6310c9a1e7c38982ed068a0c5c0a487948cf708341cb467389ca137441987ff18f119be3ff84e509ba3792336c1c1078919965928b8b17260d2c6f14657855234c2220c9490882333a0b8c1711a32256a149c2931bae2c32329c5db149919462eb8b4486a70d4c129463f95de283432a89648c77175c61944898912101a31ac5d9181117ee5e18a4689e7175c48843c593b20724511421b867e0f1427983970c36086a1d7c5c5075d08d62e282348b8316fc666430181a60c0215ac0df0569074e06681d28a63037429845b78b6e379a2d5c5c10f59126624c8e588b0318d4378406788aa019a2bdc0310d7d14ce0a886b889af06643a7425784ae135a298c4470e511416400850489e7200427943a18742137c26c89fc8a5f302c27189288943128426a84e31239128648d84dd179511064fb8b57053f070440e408f811e09de150829f05b209da139c27304a90fde64184d518ed0fb66b789348153084c16e825c80b3396c4bc4013815216cc34f8059046a004a1dfc5d918450ebe23b83f6846b085c11a83088747359c2da8d6c8527307458442358c360bc417983b307450256149809483ff0ebc5b040a980260a8c70740138882004c11a805901523c440ff8ae909c6241211ac059046a004c7fa423596ce004e05480590026143c0ff838b0776332a009c01300b208d467e85b519ee29b480380d0846b110402c823509c614c4803857c875f138c48a42358882138c2bd401380b2004c6e38314846313545064013817a02a4731801300b21a7c2d98ccb07da0ebc1df844105360fd4321806d046200ac2508ba70a6614d406482350b56178c297853116c2256c6838d19163514c62718cbc8883004c02c85b3207d104e33c81db0f7d0fb600980590b660fb214dc29b0a610fde1de83f6862b324c42940a980b2004c054831508260f042d9851308820fc48039150882702a402c83150782160402c43158152016411190070825088e06884df044504ae08a83148153004c02c863f19961cac1dd80590b660fdc11d4013815204ac2d983ab00b204ac23b8013082718ec53684df150504ae00988528153))))) (q (q (q (ReplayFast.packedGroup 6 0x354a1e8c003098a0e5c1e88ea90ac209da266c95311a1044606883c909c605c40888dd51319104624a841107730f341dc80be85330a6416e88528533214c19e8299054215848c88252898b04bc5cc44ab836e2082248c647098a214223ec2dd09550d4e02c88531b5e282c64982dd06a511ce2d48c7e87df057c0ad81a902790efe2f08a94876732cc2f08a7e8677137c19d434998ee138c4a041f7834617ba058c0b11c7102560fb87668093012404a433f9a3a33e2185c04b04ed0c2644d82f2854711cc80542178cce0d22087c2a31c1e085c087406580660192177cc7309aa31fa087c2ef021d0b1e16385df11cd0a4e23e886114710a462ee894e821f043c185866305220a4c185833f07dd0a462e38ffa821f0c2c19f8291021d086e3f78d6e821f0c2c08783090cc63faa087c10f05260d841d9410f8526016410d810f06160cfc547421b86160cfc148830b0cce0efc3f383090c36086c185833f1c1d0efe185833f077e0a4c185833f00b22a12087c675021d031e0638dde8913167c2ce8f9488fb2fc462683451701110605980b50bed10fe41d8b31069e2c645ce430b85460c2a200cf5105310ff621c827686a715841a9430b86161c5c707430b85260c2c10b805916990bce17988ec87470e8c6bb43ef80b22a3a1dfc71714b50ece2f883ab80b2298408c8fb6874317745ac437382323f1a1b8c61b0c22394a1b4c5c710110cee271897c863735d4200431799a217746b241479d96051c7b7430598ea3b3c80e85171a5d0bce2ef897e85270a4c78242f18c8613c42d84147829a051c77f429f81ee220c7424201840202042d8429385460a4610b8e0e8447088c64e414b82963cd213fc27f0b3e16847df427f9f1216747c9418b8cf2062a10ec3c708f9083e107821c844f43dc54542239936328a10ecd171aba147c4aa420f9c92392c4aa41c1837236ec0638368831f03c4241418598fa31c42698c8a823b089c42941138b8e12ca087c63d0b79042e323812f023904262e283c109ed02fe24e848d0db902e66e5902b04c1016602c8b8f00b2016c0098b4910c6371c717864d0f3e2cf47f2866480b740c402cc109017e02e402c86310026016c32687a10f521c84342810b021e2ffc6b98fdf04fe4602087c2630c62004c32687a10e4226545358a47139e05840b58a9309aa1b7c53a410b8172214a084c0b900b202fc31880130216016c32687a10f521c843428263021e2fac0848a80821f137c536410b81720164318801300b619343d087a90e421a142fd8a59068a3f7c1b98371038e09fc4ca4109868a3f7c13f8370817f383c05cc63100b202e419f805b002619343d486850f421c845ff820f1b6902e605c80590c62004c58482e5017e400c0849052817f016458482e5017218c40099053017e042651681151a0102fe5848d6100263c2428982e50c6219343d0857f09121e5a05cc0590c62016c009864d0f4202e46658721067e1ea4342821d021102e631880130c9a1e843888059161202fc05c805919963dcc64e40b98026016458486310c9a1e8438880b9017f02fc42e80d08173332c02c801316123c2410182310172000c318805b002619343d0872100b22c2478482030f521a14084cdb517fd02fe02c8a2c8173381c6ac405b98b2016605f8059022602e431880130c9a1e7c7f285db14be375c7218dc714ad016605c805b0006044c087801300b204fc02d80bf022602e44c886310c9a1e7c7f28109096a042c6498292821718c432687a90d0a1e7c3898fe50f421c44820885d02161fc4519834d1a2a0a446eb880d0bd20612084c4b5140e18c432687a90d0a1e7c3898fe50f421c444398d0715d20d3468a82911bae20342f48109030b179c35041138c6202fc009864d0f3e3f943d087210bae37745fa8fdf0b9e375a05fc65300b602e405f80031b0e043e10e8305021e186c718410f843a200418284f50c36369205fc05b0172004c6c38991038102e6429805b0c62004c00183bf0c9a1e843d487210d0a332c05c821d1b6a043a05cc631002619343d0871100b602e428685d9053e061205cc22300b61764665883918d1016e318801300b619343d087a90e421a1408982f1017202fc13182f3031e294a179c263067e08746da8bcf09aa2f6205fc2f1017e08d62eb86388173004c32580b904c636241fe8234817302e42eb8214817318c4326879f1fca380405c42f190a6044c6658801046a166a10dc2f305e20e5c1db83cb005507fe2ec8bbe8227044c0ff821b04c62ba426a8af0843706140ffc1130c62004c32687a10e220164784820304362fe40ff83af18e621744f541ff9e12080c0ff421b8c62004c32687a10e22086c2ec829f81a221744fc421b8026044c10d8f730b35086e318864d0f421c44784820304360e842ec885d19521364653421b8bb2086c118c3c117ba0e2210dcc6309b231920ffcbf90c9640146c4418f877a11dc773915107dd044e0098113031e175c57784d515cd063e318864d0f421c442eb8c5b10ba08c2089cccb017f38042d640b98bae31ec6448e051931016e05f8d87031e044c02c8c0d042e01bc2e2823504ba016c05c418f8026086c318864d0f421c440ff818f1589075e40581d710fd086e10d865284c710fc1e3887f0bea075a10dcd8704262fe41df41139242143c089838b078e) (ReplayFast.packedGroup 6 0x9ac2a18369006602f40b88eb51e4a3ca41268f1307a2105c1324033888637c46e48f151d6a3c94786814700663bcc44d80c10c8a394a019cdc9035e0c8409b86e71e060214789807703263c6401982ad116102ae027800d04b616cc0b88107009e02ac029410186d60c8c0d7810102f205c4061c30d1e2a3c7478180c31e3105e633c878d0646389401282f506562cd41bf8216820319e43c6832309ee094a006c04f0042014c119822f0a860dac006806d048a13dc13580c9088604040b881759e363c9406f86030ebe1c2c16b82d504f209bc78c400d846e0da4080800d12a20304090c0bd023f05c4083c4a1023e37540bf40c19be2261c4ae89251302241c4b5848b05ce030413041018cf21e3416380ab86d22942027c021009e014a008cfad1f263f247df80111f85013e2878d6f1cd2183c24d83c309ea0ec2010c05306d20cd4029804f00da0da4055851300aa0b741258020815718940358557045e051c2034055a04e041a027c053009e191411b85050b7e13d416e8259044200541b88db6809f014c1b4833500aa013c0298625028e0b741b4836b02420d741bc837b015615f4080831b0a1605e4012851e8157101c28980aa82430da419184ab02ea06a428c8121049a101c28983d082eb127c203405580a60da419a804f05ba01541bd800d06110156027823f048e014c1b480551242048629b8519017a3dbc7658fc51e5205344b1405585b60da43e4901b061e0e9419380fb20ba0f42027c05306d20cd40298369009e096c02a835d0b66248409041478c1e0a32090c34320f2146429b820f1eaa0aec2e5404f80a60da40278334820f19845d9404f80aa013c006835d06d62484080d0790ad103ee2f8853701f5013e02a831d045e0d741ad805306d20dac80d853f03c20f94078804f07ea090c6d7404f8582013c12e8ef907e1013e006824312421bac027907903d2041c6dc83d1060a127202ac05306d2015419a40fb841e0dca02ac05300aa0c9c090840681570f4418b405586d20cd409080ab03523aca029c0fb0ada014c11b903900aa35f41f6405586ba04dc08083ec80a703ec1ae856d0cf240e41868175143e0154352805305c2092c12886b100e23dbc7778017002a09bc09b8f29050206fc79e405380aa014c33c8a1f028e0e32010c3d10041051e35285c90d62397c7c88255088212bc7e48fa50fe622fc11386a880ab014c1ae830d028e0ce42e486b108863e4412c8ecb1ede015414380d51f4a01e41fd82ad2246446c0ca81931e7a06bc7ab41478b92096a029c679143e0d6c1b5800d0582051c3528245049209043588eef1ede3e942bf8fab1e7a3dfc1528053032a099a0a3c679143e0b04006822f0a8606841b58247047e1ac47b78ecb1e7a051c7bf80d5006606540e841a18b921ac412e81471b0a1fcc476417581f615b481c81dd06f605d42e48e5e82eb15b40ee903902ea01c40238e69126905d611780fb0ada0dec81c85c9126a097428785890422155a07dc56d0cf240e4186878d0ab202ac1c382db0cce158c2ae836502ea06dc7fc83231672226c2e486b105823dbc7658f570afe3ed479e8fa501aa03ec0d045598ada07642ac8645046e3fe473781368ab315b40ec85592072166c0388015026e0c9c1f6459b8ada076481c859b0b921ac449a8e7d0a1e0e022cdc6790f1a04842cd832304a7094c09b8025002a08822cdc22f0b13172449a825d1df20e2a2c0cf8908a63e3a2bfc4430bee3ef422a8fc88afb1b9c09b456da07202ba24ecec91f52035c24e45698a6e226c4b18ec91eda3d543438f26893b32d47d48fa30da23df2248c5c305c5081e248820713e90cae33c838703b20caa047c49d0b12023a248c5710cf5081e30c8da303d1062e33c833d05ba282c3c6818b040e0b0a034c21314164644034448d891a1242297c64116e10ef62e2836905fa2a12043c08711dd0bf623b83bd1c223ff204bc67905fa2a141e38e68810f25346f88097010e236a295cbf90531148e11b856d0b7228ea28fcef907050f2e1db83cb091914666ad898b09b634aa24fc6670cc2127c09043a58a7e0e9224fc38720360ce2099c133093d0a3630c861d051912ae0d784ab06350f4e2e38e9a87131c141e983888637142c18d41fd83fa1002282c5bf10690c6e24b831a89ef07646e8412d825a0c8c6d0815c89eb009417a822f1b6d0cee19d8c0089e73f342d18f968793016400983c887770eec73443c9879215e46ee43c98bae043c27988050f421c442bc8b09145a0f24818885d1a02144c6ac8e010ffe381a1e4cb09151a20143d0871102de0f22279c579021e004c24083d104063c241d044e585ce1822262cfe50e2616021a0c0030681126608a83030b0e354a18cc2e51cf20c62240c33716090f4614c8cca879326245168655171d0e662d58398862738dc0628361046e1bac189878a820f126408343bf81ba2cda1d2c1a710410d4e2ee8cd2866f177456e43159af23e7476f4299862a0342118cbaf09aa2ec2095c3bf14c50446317862d110d034606882310901034608880d119ae004c14c864d0f521a143d087210e22043c6838c2d140e2ba405c8bce82230344009810f09aa335c32687a10e222bc45ec8ebf14210346087801302220d4c42983d101a20cdc6cc80130c5a19343d086830e22043c1e483a50256)) (q (ReplayFast.packedGroup 6 0x13ec79a40bb8d2a44b40768ec101e23d8c0738ee501e63e0c0598f150312209435681d31eee09e405cc78f1f0102de0768ec101e2054c7b140af9e6a03f40d840a9829a3c52047c0131e1101a6109829880a702f415d401d803a01a46ca860d06de000c1098053200e0bbc65040698c460024109801d07aa37f41fe8668809b0134811401d8b8600748038ca0803b00742b8821300d2000c0b2808f0152082c02c40a98ae2282c161878c80d3084c5fc900705dd007680382131926002431187ed072e00740348003067a02a411185b319ae19343cf8fe507ee30346bd82308153401c2e18ca080d319a421c82a0803b084c16c80af003a02ec06280a90fda170c803806900063622034c6230012084c1cb876105b202bc00e80bb018a02a403480b9076e1fb46d29007082e19a421a80bb04a20b742e18c9304f2188c2328d89091a0302054c0090c460a8c14a847a803b01a405c82df048e084c12882d905ba0b342e185b31926105c13c801d0a9a007c03e81f9117601f402c81110646193441387a9027e057c34280a9037a0ddc425401d9926401c1098397076e01a405c825105ba1fb46d285c30012105c13c8623003a362400186690872030405b81328183091c02c8d6b015204fc451401d815e084c12882dd0fda170c80380090c46144423d8003052a10f4060801d036e057449a40c18012188c23d80030a22084c3f685c3200e220449a406984261fb42e19007018206d40d581b900d23a02060c0c10426153403e81c502c9030616e80c5230902e664985f0815f091c12885c3192602bc2308fee815f188c0048213072e10bc33482890006401c649843101060b6416e83b70fda369405786111c4e00ac324893502520c8c09681c4815f188c0048213072e10bc334828905ba324c1cb843101060edc6d280af038a0d840da8328815f0e5c21880831b4a02bc1e583aa815f188c30f8e27064a041402c811914c228c47988f61030e3bd2004c6130cb2197c64982131b2a17c41cb80af0012102c1508251059102be30b860b08fa38dc1b08313227902ae1098276815302a476686ab1de102a676286ab1dd6168c77240998f8e0f246f840978086153c14a9082810f13f420640858c5a115c5814079817a0f22036c0790e7901ae0358251048a092c13f8f7f1f2220647e4406b9d9a16742d18ecb048e3b02030c4eb0a6d01764f5805d00c2328403583d118d217742f08c950426295a035c139192a216429081d700c232840098c73022a328c6ea8bb680d314442ae406180d2124402e806106ea31fa030c4b5176e01ac60a836119462d241a782ed00c224f4262870f0e5e410473a81bd02b229047a9818313d501ae2e184ac80c301745db8ca305ce018433a8a3f08122d2463f834f03761c6c3ec821b18e50186646806109c231ca030c06b182a19dc1738ca300c214045a48c7f069e040a035cca30696045c4f54061947e32344f581c3021a3af41308c870e2a142c24b864f1c1a058441083ff08be0184034c13919290186710889080bf211c1a8405d821e2b4a02ac6830e221262027c6850cfa1a0405c404d878a070c3368c48808b0134185404183ea043c1104021888a1064359401ba18e427c2618453116a32ba008c04106650036153817c800f00343118007028e004400d8109004204841de4033a00a0342010d0070315006e02e85c50af20c3425183c10fd2366400d8085017a017c7c88fb91f4a0fec37790a90abe1a4c010824b00da01541c1402184b63b2c01a8eb1075a3bbc20b804880373a241394011804202f408f801b001a150c01080070c46051c291804f00d600cc022824b01da110411180108067001c01080bd001a188c0a3801b0a1e01a4291804f00d6096c01983151dde39a4287862300c20e047b740338c4600cc74f406b8b1a27d2019c37d19e5006e00d800c8043003400d8ff1004224d2003c00d045e08dc01982450482021c035806d200a0344003805d03160ef2003c3c100aa001a043c249048208dc7f886a5126a364c7f8805f151d02167f88a8e80bf0344029c3c707a900ce00680330b8a02a4029805f017a3ca47f885c5017a0cd411b823311860bf4068823f0f1e02643f9405f877a01767f8833480a7003401985c5015208dc11783c100a6013c10c80070cc2199c08e40538782042444882371fe203ea019c00d1fe224d411b822f001a006c2878033009e08642ab404f97f20342019c00d00360086034809680373fc4057400d810e014c010804f001a00cc1ad835d04d601b4064801b06f60b741b48743058e0944166806d0192110c135805f061a37c46e48f150f3a3c947948ed3028e07b4069805d0b32191404283e11e423c641eb82290a4a2a5c2938f2680bb156c12b83d704fd006e221854306d204841b58df11e2a3c6c79282a701be006c13c82cf17ee1c3200dcf1b1e4a037c78a835b06d60c348a88ed3015609540ba878f03d63c6402e801b03e102ae153830d049e05f478940878066003402780210cf2014c1b4836b0f1a021c1288171064606bc5d28dc91e52030c712802509fe04dc59a83a3018a3fbc335408780d619e43c6806d01220c8c1b484f7026e009411082550a7a0fa477383d1010e37c47928f211e3e00ec769403380a60084027800d02020d74055833908860de41bd82dd06b6) (q (ReplayFast.packedGroup 6 0x3b9403180770d26061c8638f4911120302033cf151d8200c400280630d26427c863877911123cd40338f87017722147c440678a863b0429d84eb0a2a020c78a8031000a00045fe8f911f12160425d80670a523e4c0d2822b1f090286050806281730f3c37d8564816f12cc7c880131461029604480a51d820f9c02e40a59e2a00dc00280770bc20b4a044cf8d084e3e347c484471e2a00dc044408b9e2a061c07c86930d2a029489681731e2a061c000819f033a3e3c7c2845f08ea107c04540b39e2a060c07c800501661bd476080b51f0d007e00084ed08b23c5436781fb016e3e0c00f82bd065d02de78a80f903261b3c0b984eb000213b405b8f93000a036c0e685430a763e1c78a80f908b2001437a85470d6e3e3c84f8539096a3e2422a8726816f001415f82cb1f0602a47c240b58736011c1f38caa81673c540c98fd71f1a03542998f870a7613ac44540ad83263c5407c8f35015a3b0406a857b0a661b3c7c38173015f13ac29d40ad837a056479a8f1501f200140168f870dea1adc8638eb71f1102a606d81d481333c5400281b7035a06cc79a8f631e92060c7ec40219db643840104035806a2e1a043c4170862021c234408b9f02074c7c1400f832a3f64260800f0dc101de3a080cd0e99019620b84210ac23b92025ce7f1dc900ee2608f88801f427c86383db001e048a017cf0709d1002e260800781421d02002c02f000a3e3409f802d00163d8c00385550716043c68c8f14800f3c540058f63028a400479a400580163d8c09f8001000a001c0618ec10ac24544288902905ba078a003c13f0002002c7b1803b000e012c0ef4007800a002c7b1813f035606a419180070d4a15848a881131c02401c08780991e29001e00580071ec5012e01d85431f12111c002800b1ec604fc0008e3b1c7a07640208ec101b201947ce88691e2a105c00a804b028611a47c38f350eba0e4409b9115096a0f6a032ce3d1c76000409f800b1ec600ec0ec887c808321f48a8403b9f12015c002800b1ec604fc00081e103c606440d381ad03560dac7a48f8f1f0a01dc01d91510e8609e432b8f828077002c7b18001027e0784003c1a902963b02002c041000a04fc0058f63035204dc0118e3d02760004087800703bd0016772800b1ec606a409f808b000a04d4011806501a63e2402b800b1ec606a409f8f15006e3a1c7a48187026a03d401280a91f0a06743ab8f81057200ea054c1a9026a008c1bd80c7083d022e0028f1500163d8c0d4813f000238ec71e87c903be10242868c531be202f47c8824d117a0f42002c00500833cd40a28f14800b00147c3802f000204fc6998e5f021e3c5402083c11a3101060058f63035200147c3802f000204fc6998f89088e3e0c12a80471dca034c0f081df0a860dac301875f0e160b5416b8f8104f20102044c0d308d6022a002c0051dc9019622584491f26124c7c7403b80ea09c416282791f26022415b91108053015c7c4400b829e3c52000c0011dca002c76080e31ec6054c8b780b71f1a3e2422380011dca038c7b1854b01ca2e8c7c1400580763e22000c029015a02d400080b3000a3d8c2378f8300163b0403286ab04f20a1413e80b91eed021e2228f8a80cb002c017c0c31d8100a605b84271f1900160058ec1005e000405b8f8d0a962e1c0a986950d3244b42c7819b1e9200a47c38f3b082e1074002402980163b040178b870d2a44b405b8f8d084a3cea005cf8901c23b940748f63000202dc7c6800b1f0e00a420b841d1f160e6c0e7808709d63d2403288771e29019636a8597162500a605b8f8d01d23d8c0708ee50a621d6c8968f3a801703a47b180e11dca02dc7c684250a621d7439f885b1e2900160028f8a800302dc7c68f8f0a8a3e3c7c480011dca002c7b180e9005202ec7c5402981d23b0401780b71f1a112435a80b71f1a02d420b84251c3e3e1a005c07500ae02dc7c683bf001602dc7c6844900523b040758f83054a3e04062875d0eb6445470c912d00ca3e2c1ca841d10f62ca420184c3011b3d242758dc11e69019605b8f8d00ca02347bb81f50589019620b8425052e0e6c7c34029816e3e3422480cb00521d74213846880173e4c0058f8301d63b040778f63016e3e34196875d005343a40548740801701d402b80b71f1a112406582ab056a1d64345891704d2068c7c280af1e9100067c480571f1e02dc7c680e501c63e0c7b180011f1601ec0058f9305560efa005cf8b01c23b0405b8f8d1f1e00a40058f868053112401a8e6080173e2c1ca80e31ec606640728f8300ae02dc7c684490196002c7c08163222a1b32005c04b1f1603940708ec1016e3e340058029051e1bb402040299d8201947bb400b816e3e34349909f001641b2000c0e51f0602dc7c6844901960004349869d213e165c0148469056a0e3c20b82971f2500060728f83016e3e3422480010c0500a605b8f8d01ca3e0c15a8f9301c23b0433f800b8b321102000c0e31ec603847608057016e3e3422480cb0eba1d6488a802909ae0004134800b027e3fb47a483db096a06ba014c0e51f0602d415582a51f263e04068840f00520b12068c0e11d8202dc7c6843118723e1a000c0510eba1d6487484d70002018a062c0b70c063e32061c1511e2902ee760802f016e3e342248ed6816f039c0768ee51d8202dc05d87408183) (ReplayFast.packedGroup 6 0xa644f6402d80622e1c87a822480533c540c4804a801f00647c5800f089a3e22007c0351f26019c7c281971f1e00647c5807b1e2a00040078ec1006203545c380510d2a1a6415482b3225a163c7c18081006e02640d98ee50a963d241458f8d030614cc36c8f86801f00d47c980671f0a3e3c0de80191f163c540008043005200fc15482b31f06020412581b3036e3ddc7a4815901f2060c0078251005a3e447c3858507263f5418f85950d79003e78a8f8f006a3e4c00080671f0a010c014803f056602040d98f49030606dc79a80051f1a152c0078f8880873e3c23181bd1e2a001471d8e3d01ba033c06d8f8d1dca3e0c03e84cf04a206dc7c8824b02b239fc04b8f7707aa1a947c38b730b0a38042538956807f3e3c01a8f9308c6019c7c2819700323e2c03d8f150002465c3b1868b225a1c2c37080371dca01f4021803f030602447a482790366032415f81671f0500fe0cb80191f1601ec8cb912d0d161b8401b8ee522361cfc00286f901521c0c2a18f831f1a117412883e71f2200fc7c34037832e3c540028189005e1ab405481cb04f23e0c1b58746806b019c7c2819700323e2c03d8f15000a178c15b80351dca00dc067818900a23e2402b839506621e0c03586e101523e0a028c05120de2e1a01ac0351f0e019c7c282b71f12015c032806d9cfe3e32032c0191f1601ec00080dd0a96200c2cb8049810e1dfa01ac02900323e2c03d80671f0a065c15b80351d82019406780db1dca3e0c1288f91007e1cec84f8b1d1f1100fe00c8f8b07263c54253803f063e0e9c2c2841700923dda032c0191f1601ec0cb82b7006a3b041c98f15094e00fc88d873f00ca0e9a01ac05101aa41bc01a40679f1e00647c58f15000206e4033845b08463e040388f87007e129c1c980751d82014406a80350d261a5487486890abe0e9c2108ee500fa0f5c7c9806d0622064c0ca808c80eb3c540388f87094e3e3c00c8f8b000a000403a8f930e3a0f5c772807f08421a8c07c8f4880eb3c540388f87007e3e3c0dc800100ce116c2118f81037a00647c582b100ea0e1403f807d1e921c8c77287bd08421aea03ac0191f163e042ea8f8700023e0c03a83eb049e3ddc13d8701024e105422840759f020ac400c8f8b0baa3e1c7c88f89163a16742c940719e2a019c73f8ee503120292033cf15000a3e342a580671d8200c448540679f1a00647c58f151f12019c7c3841900ea01c2033cf8d00023e3c0178ee500fa0f5c7c98f8900323e2c1ca80671f220fa402e40718832216a033ca43222a1d74589402f9e2a0624044401b995e130c364919d0e4d006600d8ee5005e010c00c8f8f1e2a00047c484bb0126105c21684311f1a3e1c77b8f0110b500be00c8f8f00363b941fc8ec100ce01c406b8f8d1f0610b40248f89003f12ec78a80051cfe0f447c384a7005e221200ccf1500363b940028019082e10b42188f8d1f0e020c00c801b1dca021478a8433003e3d240008e3b1c7a022c0c18f63035a21f404dc06f00b9022e00d8ee500323c542188f87094e3a5c503408580363b9400c84311f0e10b47c684170002024478a80050086020e7608edb0d2a157c42d8f888033020c00c86068107006c7728001012501de2a98482803f007c06340758e7e1d74298401f80ea006c77283f9003e3e340388f15000a15842188f871d2e129c4ef806f119901d600d8ee507f2007c7c680710a8a11242b0841708623e1c03a846901821d7203ac01f1f1a006c77283f900e215842188f871e2a00fc20b91510a8a11240b08005013a026c06e80df1ec63e0c062828b211e3cd47c08f77097a07bc0fb8487031901c676080d900cd007e00d8ee507f2000471d8e3d085a007c7c7807109f215846bc8ec100ce035c06a8f831ec60e0414a85511a1901c600d88411dc9007e27e884080373c5401b801b1ec6033c0c480c301123e3c00f8f4909fa14ec7c384a704da3cd40a085430479007e00d8f6301863e3c78a8189011203e40c980ad036e007c3468fd501663e1c371853b214e131a00fc6e5003d006e0418f15000a006c76080cd0e8201c47a481870a66022c04480af1f0d01c600d8ec1000a3e243a086990b221a542af8693213e0fe403b8f8f1e2a13f4038853b02ee3e1c25a84a707221c9c1ef84e9063e11542da808480e30fe400d80771f1e13f47608f8908be03347c6826d202a032c79a401b80e23e1c05a801a80e33e2403a80711e6a3c54068801b08da3e3a038cf15000a00040d4815500e2005402381371f0e20dc42640759f123c54002801b016a0fac7c38f91094e01d479a8155014e3e3c25d88850e8a1d2484285910dd213a47a480bd1d0d029e2a9900080eb3e241c88f15094e015c01b8075000a000407b84c101a23e3c0d680e10e4e0f7c053827f1d0a0a7c37f80810d821b241748f810abe17b40f7831f1f7613a2070c4a7006e1d142af8429074d034644490191109006e7c48f15000a3e3404480d3030e3d240628f35019603447c785450035034627e845f2029032e00285430036031e7c784fd02d1006e223801b06b103160d3826d201e400407e83631061030e1fc80771e2a001406781990312151c04481cd016a1b947c380c1a22a02ea03bcec1019a019e7c58f151d8200c4002806717423e32033cec10002116403384831e2a00c40028417085a)))) (q (q (ReplayFast.packedGroup 6 0x106672803d142500fe53e8a7b0bb634ea01ec115055d00ee2eb8d44806f00ec1318036807719343d0871122ee270c0198bcc806f004c32687a10e2245dc5f185d9177500d6109801c806704541818efb227d00c66d58298805f080c1e84017906e1cac1e08cca801f01743958ccb092a00bc1e68383002e1984289800f1d4d00be001821302ca00c400486dd0ade082c05f4017802e196c2804017802e00bc01880030dba162c0b28410802f1ffc01780310c8e000c24a86250cc2197428986dd073a005c27f8181008a0e2200bc577012a005c0fe40318c3600c46cd803117c2332a018c03105ea0bdc019807d00560ed430b83b9199500ce5c88ccb05ea000c055403185ea000c022402f8ea219845da401b8c86005c00d8a4505e100b633b8ffb004b171c02e401f805a009402e83bb19961f8400f8852804b00bc26a8d010bae00bc26a8025046a33d2017c025046a349a012c2ef005a00941d78614805b3f8c017802d005237aa017c02d0a5600a41098a58805b136463f8e010bf100a6700805c804b08ec14d80251ee611ca012c5090bae335426e8d26804716ec6aa4021817a193200ac1c900bd002e33a800a800b0054002401f8782081a00ecda90065006e2ba82008033080c295400f8426007414c400b8cee0a4a003c5a5000e0064109801f0531001e1fc8b0d0c562ad40078af900162ba44d4816b0f121dcc3bb87a30d0219348b28006801f006400d800f0531007e00c800b0c6e10ec02e401b80162ba431b84e309aa01744828af10826042c02c401980322bc4005820880332c1400c8aff003601740058ae90bba2b741e484e3120a104c5628dd90a2a2c3415d834b1569006e03c8b048033002c2d3400f842628da005c00b146e003c582800b00d1003e19b800b9c022b4a003c0bd1541001601180250261000600d800b1f12003c7b180191f163c5400280071f1a00048008ec1006203640504001800e3e3400d800f1ec6002c0d48f8900323e2c0008e3b1c7a150c00f815500423b94069841d1df900862b0804108720db200fc0071f1a00647c58f89089a008476040078036002c7c4800f1ec600647c58f15000a00b42a185530aaa3e3c00f802902aa3b040038ee510f639fc3a48f870b222c42014c00f1ec606a400c8f8b1e2a001400081df027604d474387ff0eda03fc7a4830709de133200fc02d001638ec71e801f0052003c7b1802d0002002c0d4801f03be314c2aa8f150ffe05c200fc00f1ec600b42a98f8f0036002c7c480191f1600140008155025e3b040038ee518fe11dc6f9801e805b006c0078f63001600647c58f89072a3c54002800120023b0401880071dca21ec0518e7f0e92157c7c3859110b6129c20b84e91be60f4200dc00f1ec6002c0d48f89096a12ec7c7802d00363a347c6401b9f12002c0078f63005a40047608f15006200040d481e103ca12e425f84b500323e2c1ca844d00ae01ec0028e3d003603640108f8700c6136426986930d2a427c896908506aa00bc09e8a41002a03d47a4850302360c042b582e91dca1e5c7ac82d110d21c6c310831916c63d3c382402f9f12002c0078f63005a400476080191f16001478a803101b2018c349909f06aa166434a912d0d12113401084d9096a006c7c38001035207840f28129207200bc7728f59082e230427580fa805f003c7b1800b03523e2400c8f8b1e2a0c0420e8f4907ba2302016cf8909763e3c25a800f1ec6002c0d480191f16113471d8e3d0a86154c7c680211d82055409d8029828e00a2010c00f1ec600647c58f15000a00c406c802100c63e1c34e859708d2105c20e8f591dc900a66b7800f1ec606a400c8f15000a00040ef813b035e40e46298f491ee237c4252896102d61282005cf891e6a13047c480191f160e542268f35001600bc1f180290b3217c2014cf8900323e2c1ca844d001600a43608e19080a17347c9402980323e2c7c48f35001600bc1ca844d07c600a478a80f700ae01ec0028001024a32bc0bd8ee3061a3e3c7a48f8500fe0f5c13f8f91049e3ddc01e802d080a1d4c28381ef0f0a3e02016c00100fe0f5c00c802c805f3c5407b80191f160e54226800500021d143a48e19202e10140928caf02f63b8c1868f8f1e923e1403f83d7005b1e1440840299e6a3e2400c8f8b1e2a00147608031005200b443d402980763cd200dc0191f16001476d80d90d3a165c486400b9e2a3cd407b80191f163e24226800f1ec60014000841700523e340058f8700363e3c22d8076805b1d248ce90170d3a027c742400b9e6a00a47c684171f12003c7b18001005a3b940058ec107ce00d47c781a3005d00d62a9847e805f130478a80191f16001474286c9233a21ea005c0191f160014005402d80da00a620b80191f16003c7b1841d08323b947ac8f86801f3e24014802f1dca003c7c6854901ba00647c58001072a00b47c384bb099644543ae8048805b00647c58395001e00a47c6854901ba113c20c84690eba00d488a84ca805300dc3b48f15001e00a47c384a70a8e001401684e6806f00a47c3800f213e02ea01ac4bb001d00b625d8f88805300a40078199000a151c01681cd019e012a016c6e3225a00d478a800f033200a42a3802d1e5e3b0201acf15001e06640148547005a3b04772822d082e0f9c02387e313ca02dc05c824f0b86) (ReplayFast.packedGroup 6 0x17c413a8013002e00d4017802d0c1a011c7db8fa11f6217540c289cb10a5004e00e85f1001e00bc00c802d0c1a40bc02380351272005c7d78fb51f6e01742ce8023001a004c4c24017808e00cc005804309a600ea009c0170025003e248800e8013005c004400b8016003a024c4c9001d011e74d800e808b0f4c0074043802e10fa020c01705d500fe1cc800e807b005c436403b802e189a01cc2e3001d00de00b8db0806b12cc00740339ff6003a018c017185900be00b8360805b0d5c007402b802e3122012c01703c50036006800e8003003c02e88a9002e0094000886d02d900a6454800e804b003c02e800d8b8e40fa000c0011d8e0544792400180023dac0a78f248003003c00b8025027e000479681e703560c8c12482e28003003c012830d027e044c2978def0d4a09241288f7b1dda00040068fa6804b003c09f8029081215040128f388053005c09f81e2804b051479240218226003a00fc00f1152017200ac10f0029007670a800e802b005c0b880148037171c00740198b86003a00bc02d001d00560f1804d1e19004e6b68c551a4200545fd4011804a003e009800f002e401c02e40038b66000c25880108007003c1e380111926000a008c0110036008400c86b08023017400d8021003e0c342d983e71c0202c420d802d06ce004474d8029027638fc00e4011805a16cc18680b108360d9c74d80291d1a04ec71f80110056312461b84db125d00ae1a68352802300442428968803f006c7af8021003e2e12014c02d1d36285402481f280430f0410e401f9ebe017470083a08037006c1e0801f0033380400c401b8036007e2d984b2803b25fc6b38c51170a0d34242401b8d620f3434f85b316a61592001c003150900660018316802f000c547401380063a9a007cda700070174007801f1072000a007c00f000600a452d400f800600ac014810f07a2080c00c4003801e00ac00980030ae5004e007802b0026016400b805c8027000c009800f02de11e426f8cc8802701740078003006a33da007ca5f002620143d0871114da00e400782030606045400d400f801e007402e401b8042265a007ca6714b60174017801b00de000c325804b001e057a00dc05d09aa00bc001841300a22e1403780030036346a017c4e305e500ae01a805c803704bc00781568033004c0018ad900ae0d7c0ff8bf280070f2408780030f421c4400c8579005e00aa00cc05d00320f242bc8017802e007a00cc0191c020f2400187a1007216bc388826105fe17fc30085fd0b0e0bec5e740199c0200e417c8170800b0f6400240178f72003e0078eab00b9003e00781db00b5003e007801700b9003e1e4810f040a0f245bd8aff19de287408a8013179100261b08009087e0a4c2f585171131001e7de84bb1f89001600380051a9200640878af9001e38546a0400f801e28fc6a58633142e34f45ba8be509ca159c1a2804f081214b43dd8d0f096e19c200cc01b001d001600c897300c600dc0018005142e00c43d08d3d00aa339a018c037142e001467380bd00c6003c019820300ba0f44018843b0c3218342b78bc1003d00de007806500c6011c1d7805c800b2f9403180370792000c3d0871122ee0b9c2eb80051a9630fc3d486850f421c8473a9181073e25ba01bc10f15f2285c01b803b200600ec00783d1043e083444985648077098c1d9403780ca000c3d48005187a2f7c0278d4a8033003c087805d003200dc01d8e0107a2080c7b9806514262bd46fa8002807700642718ce6806f001c00c8d4b021e0f2400187a90d0a00dc4d18fff155d00de02e803700763804022403b803200dc27189fe806f00641e480030f421c4402e84e3021a0c0c10183d11c02339a00ccd49142e001c0078063147e352c7018b74801f34d40878af917ca0b9c0028c3f142e071c6a589430696017c51587310d22343c08a872104060d04673896f106e097c1418b9114fe3aec1e68400800f30fc002ca930076003c0028007003214540168d491a9600f405e8bdf142601046ea8cbf021a25c2002c02d1a92001c00283d10406352c315803d017a00da003c0071a69006601e802d1a92352c0298343000e34d433c878c800f00b46a4800709b2343a007c02d00723522003c02d1a92043c003803d0086003c01f802d1a92352c315803d017a006401b4043805a010c6a44041805a352401e80bd17be0b9c020403d805a00f46a48065879234f201ec02d007a3522023c3d10406023c5ba403d80c62dd450b801305ca011c01e8ce680c7043c57c40579f3627ec6624051861a0162025c215067d012607781e4808f00647844039821e001a015c48122ee00e2010c5db145900260088d21001212a200dc5c30965002624484f2800b14440048d0a800702f440280031cca0082001c003001e02f44028a95000a02f44028b54800b000c4c88003001e02f4402812b017a20142c14003804218b405e88051ada02f440280031e9a0d22001c8a1017a014402588050092011c002801b00062d9402b4003808e00140018165004218a424784f10b81006e0018165004218a40978dd909a234fc29a8063005608e400d406396ca0f4202bc4e305220ea2002c051017a20140238605000a0d1c28d40519926011a025c0bd100a341a024c0bd100a3d3419d4047817a201452f40458bba27ba021c4df19cd)) (q (ReplayFast.packedGroup 3 0x35745bf810f15fe25ec7018a228013007c2338009001600140178e288017007c233805d001a3d1c01081c1001200147b48ca51e6e05244bd400980ba006c019801f08ce0034005803709b600f2002c011006a0094016860f0066198402380350136017400680f10026002400b84711cda001421583f2802f106c058877d09da0012009ce010082063a004c0470072003c04d805d07e6002401383ee8013004c04d805d001a0fcc0788471086e00240d4815a8013007401985f10cc6370c004823f05390026023803500c200e400e825b001201cc2a640139c1e003e007803f00b9003e00c802d0c1a01245a9800f003a) (q (ReplayFast.packedGroup 2 0x183c0198661008a00042038cde8003017400d802900420114007810f000233bc00180071f8a070401d8fb4800f00c46838b6115d2391c67b40038a3a341a000c05d003600b430780330cc200840228009000238041c1877d0006001a004c009008a0172004c05d00420024015801f00ba119c00680210012) (ReplayFast.packedGroup 0 0x5d0042000c00084a30029000e02e80051035000602e801b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33583 : (runProg 6 (evenMask 217) (s33583,get4 s33583 0) p33583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33583 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5014 u78 78),Z859,Z859⟩,⟨Z1888,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6268 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4596,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5294 u117 117),Z1082,Z1082⟩,⟨(R Z2079 u120 120),(R Z5678 u36 36),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),Z4792,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5402 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2342,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2342,Z2342⟩,⟨Z3525,(R Z7055 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R Z651 u93 93),Z4892,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1652,(R Z5493 u127 127),Z1652,Z1652⟩,⟨(R u54 Z2572 54),Z5972,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3757,(R (R Z7568 u28 28) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R (R Z5038 u78 78) u117 117),Z915,Z915⟩,⟨Z1931,(R Z5604 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6340,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4668,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),(R (R Z5324 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2125 121),(R (R (R Z5705 u36 36) u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,Z6664,Z3373,Z3373⟩⟩,⟨⟨Z514,(R (R Z4822 u93 93) u117 117),Z514,Z514⟩,⟨Z1386,(R Z5426 u93 93),Z1386,Z1386⟩,⟨Z2415,(R (R Z5808 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3591,(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R Z4942 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5514 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6044,Z2623,Z2623⟩,⟨Z3859,(R (R Z7643 u28 28) u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4414 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R Z5219 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1976 u118 118),Z5630,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3048 121),Z6420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4732 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5344,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2198 44),(R (R Z5740 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3424,(R (R Z6808 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z547,(R (R Z4848 u36 36) u127 127),Z547,Z547⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5442 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2453 u127 127),(R (R Z5829 u56 56) u120 120),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3641,Z7262,Z3641,Z3641⟩⟩,⟨⟨Z770,(R (R Z4969 u78 78) u93 93),Z770,Z770⟩,⟨Z1752,(R Z5537 u93 93),Z1752,Z1752⟩,⟨Z2706,(R Z6116 u74 74),Z2706,Z2706⟩,⟨(R Z3974 u78 78),(R (R Z7756 u28 28) u92 92),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4544 u56 56) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z5652 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6492,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4771,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z5373,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2255 44),Z5759,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3469,(R (R Z6936 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z599,Z4868,Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5470 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2505 u108 108),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3696,Z7369,Z3696,Z3696⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4993 u36 36) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1790 u36 36),(R Z5561 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6196 u28 28) u92 92),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4244 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R (R Z5020 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z5587 u36 36),Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6288,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,Z4614,Z268,Z268⟩,⟨Z1104,Z5301,Z1104,Z1104⟩,⟨Z2083,(R Z5687 u36 36),Z2083,Z2083⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨Z446,(R Z4798 u127 127),Z446,Z446⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R (R Z5412 u56 56) u117 117) u120 120),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u126 Z2377 126),(R Z5788 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,(R Z7065 u74 74),Z3548,Z3548⟩⟩,⟨⟨Z663,(R (R (R Z4898 u56 56) u117 117) u120 120),Z663,Z663⟩,⟨Z1656,(R Z5499 u117 117),Z1656,Z1656⟩,⟨Z2590,Z5988,Z2590,Z2590⟩,⟨Z3789,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4360 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u54 Z1943 54),Z5611,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3018,Z6360,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4684 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5328 u36 36) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5710,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3380,Z6688,Z3380,Z3380⟩⟩,⟨⟨Z522,(R Z4826 u36 36),Z522,Z522⟩,⟨(R Z1391 u92 92),(R (R Z5430 u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2423,(R (R Z5813 u117 117) u127 127),Z2423,Z2423⟩,⟨Z3609,(R (R (R Z7135 u28 28) u74 74) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u36 36),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2661,Z6060,Z2661,Z2661⟩,⟨Z3864,(R (R Z7694 u28 28) u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4440,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1986 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),Z6440,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4738 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5351 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5746 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3430,(R (R Z6845 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u44 Z553 44),(R Z4855 u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1556,(R (R (R Z5451 u36 36) u56 56) u120 120),Z1556,Z1556⟩,⟨Z2463,(R (R Z5835 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3647,(R (R Z7322 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z777,(R (R Z4977 u78 78) u93 93),Z777,Z777⟩,⟨Z1756,(R (R Z5541 u93 93) u127 127),Z1756,Z1756⟩,⟨(R Z2713 u120 120),(R (R (R Z6130 u28 28) u74 74) u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z3996 u93 93),(R (R Z7768 u28 28) u92 92),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4560,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1046,Z5272,Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R (R (R Z5660 u36 36) u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6512,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4778,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),(R (R Z5379 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5766,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3489,(R (R Z6992 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z606,(R (R Z4873 u56 56) u120 120),Z606,Z606⟩,⟨(R (R Z1605 u93 93) u127 127),Z5475,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R (R Z7444 u28 28) u92 92),Z3725,Z3725⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4998 u36 36) u78 78) u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1860,(R (R Z5565 u93 93) u127 127),Z1860,Z1860⟩,⟨Z2840,Z6212,Z2840,Z2840⟩,(R Z4092 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4288,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1921 u117 117),(R Z5591 u36 36),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),Z6304,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4636 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1110,(R (R Z5309 u117 117) u127 127),Z1110,Z1110⟩,⟨(R u57 Z2100 57),(R (R Z5692 u36 36) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z6620,Z3333,Z3333⟩⟩,⟨⟨Z456,Z4807,Z456,Z456⟩,⟨Z1358,(R Z5418 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z5794,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,(R (R Z7075 u74 74) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R Z4925 u36 36) u78 78),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u118 118),Z6008,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3825,(R (R Z7595 u28 28) u92 92),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4369 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,(R Z5616 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6380,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4702,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5333 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u74 74),(R (R Z5722 u56 56) u120 120),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3386,(R Z6731 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z4837 u127 127),Z535,Z535⟩,⟨Z1464,Z5434,Z1464,Z1464⟩,⟨Z2431,Z5818,Z2431,Z2431⟩,⟨Z3615,(R Z7144 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z4958 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R (R Z5523 u36 36) u93 93),Z1740,Z1740⟩,⟨(R Z2665 u99 99),(R Z6076 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3880,(R (R Z7735 u28 28) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5248 u36 36),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3119 u92 92),(R (R Z6456 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4743 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5356 u36 36),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2241 u99 99),(R (R Z5750 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3446,(R Z6888 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u44 Z561 44),Z4859,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1569,Z5457,Z1569,Z1569⟩,⟨Z2488,(R (R Z5840 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3663,(R (R Z7343 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨Z783,(R Z4981 u78 78),Z783,Z783⟩,⟨Z1760,(R Z5549 u93 93),Z1760,Z1760⟩,⟨(R u54 Z2726 54),(R Z6160 u74 74),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4030,Z7788,Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4578 u56 56) u120 120),Z189,Z189⟩,⟨(R Z1072 u117 117),(R Z5276 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2057,(R (R Z5668 u36 36) u117 117),Z2057,Z2057⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6536 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4783 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R (R Z5387 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7000 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z620,Z4877,Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z7455,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z823 1),(R Z5005 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u99 99),(R (R Z5571 u93 93) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6236,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5034 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,(R (R Z5597 u36 36) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z6320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4648 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1124 u118 118),Z5314,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),(R (R Z5697 u36 36) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R Z6644 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4813 u93 93),Z462,Z462⟩,⟨(R Z1365 u28 28),(R Z5422 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2403,Z5800,Z2403,Z2403⟩,⟨Z3572,(R (R (R Z7108 u28 28) u74 74) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4937 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R Z5510 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6028,Z2613,Z2613⟩,⟨Z3837,Z7604,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5198,Z958,Z958⟩,⟨Z1968,(R Z5624 u127 127),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z6408,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4722 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2191 44),(R Z5734 u117 117),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3413,Z6748,Z3413,Z3413⟩⟩,⟨⟨Z543,(R Z4842 u36 36),Z543,Z543⟩,⟨(R (R Z1472 u30 30) u61 61),Z5438,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2449,(R Z5822 u127 127),Z2449,Z2449⟩,⟨Z3620,(R (R Z7252 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R (R (R Z5531 u36 36) u93 93) u127 127),Z1746,Z1746⟩,⟨(R u84 Z2696 84),Z6100,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3885,(R (R Z7746 u28 28) u92 92),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4504 u36 36) u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5261,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2007 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6472,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5367,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2248 44),Z5754,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z4863,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨Z1579,(R (R Z5461 u56 56) u120 120),Z1579,Z1579⟩,⟨(R Z2501 u108 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3689,(R (R Z7361 u28 28) u92 92),Z3689,Z3689⟩⟩,⟨⟨Z794,(R (R (R Z4988 u56 56) u78 78) u120 120),Z794,Z794⟩,⟨Z1779,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6180,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4058 u78 78),Z7852,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4588 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨Z2071,(R Z5673 u36 36),Z2071,Z2071⟩,⟨(R u126 Z3306 126),(R (R Z6552 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5394 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2330,Z5777,Z2330,Z2330⟩,⟨Z3519,(R Z7038 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4883,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1634,(R Z5487 u127 127),Z1634,Z1634⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3750,(R (R Z7522 u28 28) u92 92),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5577 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),Z6252,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5015 u78 78),Z864,Z864⟩,⟨Z1893,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6272,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4598,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z5295 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2080 u120 120),(R (R Z5679 u36 36) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3320,(R Z6576 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),Z4793,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5404 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2344,(R (R Z5785 u117 117) u127 127),Z2344,Z2344⟩,⟨Z3545,(R (R (R Z7058 u28 28) u74 74) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z653,(R Z4893 u127 127),Z653,Z653⟩,⟨(R Z1653 u92 92),(R Z5495 u117 117),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u54 Z2573 54),Z5976,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3762,(R (R Z7578 u28 28) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4340,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5039 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨(R u54 Z1934 54),(R (R Z5605 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6348,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4670 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨Z2136,(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨Z3375,Z6672,Z3375,Z3375⟩⟩,⟨⟨Z515,(R (R (R Z4823 u56 56) u93 93) u120 120),Z515,Z515⟩,⟨(R Z1388 u92 92),(R (R Z5427 u93 93) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2417,Z5809,Z2417,Z2417⟩,⟨Z3593,(R (R (R Z7131 u28 28) u74 74) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4944 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u99 99),(R Z5515 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,Z6048,Z2632,Z2632⟩,⟨Z3860,(R (R Z7649 u28 28) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1000 84),(R Z5224 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,(R Z5631 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R Z6424 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4734 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5345,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨Z3425,(R (R Z6839 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z548,Z4849,Z548,Z548⟩,⟨Z1553,(R Z5443 u36 36),Z1553,Z1553⟩,⟨Z2454,(R Z5831 u127 127),Z2454,Z2454⟩,⟨Z3642,(R (R Z7297 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z771,(R (R Z4971 u78 78) u93 93),Z771,Z771⟩,⟨Z1753,(R (R Z5538 u93 93) u117 117),Z1753,Z1753⟩,⟨(R u84 Z2707 84),(R Z6120 u74 74),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z3976 u78 78),(R (R Z7762 u28 28) u92 92),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4548,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,(R Z5267 u127 127),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5654 u36 36),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R (R Z6496 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4772 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),Z5374,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2258 44),(R Z5760 u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3470,(R Z6939 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z602,Z4869,Z602,Z602⟩,⟨(R (R Z1602 u93 93) u127 127),Z5471,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2506 u108 108),(R (R Z5859 u117 117) u127 127),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3708,(R (R Z7413 u28 28) u92 92),Z3708,Z3708⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4994 u36 36) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1791,(R (R Z5562 u93 93) u117 117),Z1791,Z1791⟩,⟨Z2825,Z6200,Z2825,Z2825⟩,(R (R Z4076 u36 36) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4246,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z5022 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1918 u117 117),(R Z5588 u36 36),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2954 121),Z6292,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4618 u127 127),Z269,Z269⟩,⟨Z1105,(R (R Z5304 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R (R Z5689 u36 36) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩⟩,⟨⟨Z450,(R Z4799 u93 93),Z450,Z450⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z5415 u56 56) u120 120),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u126 Z2380 126),Z5789,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7069 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4901 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u92 92),(R (R Z5500 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2596,(R (R Z5992 u28 28) u92 92),Z2596,Z2596⟩,⟨Z3818,(R (R Z7591 u28 28) u92 92),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5050 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,(R Z5613 u117 117),Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R (R Z6364 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5329 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),(R (R Z5714 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z6704,Z3382,Z3382⟩⟩,⟨⟨Z523,Z4828,Z523,Z523⟩,⟨(R Z1392 u92 92),(R Z5431 u36 36),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2425,(R (R Z5814 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3610,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),(R Z4950 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1736 u36 36),(R Z5519 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2662 u99 99),(R (R Z6064 u28 28) u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3866,(R (R Z7695 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z5237,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z6444,Z3071,Z3071⟩⟩,⟨⟨Z334,(R (R Z4739 u36 36) u78 78),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5353 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3441,(R (R Z6846 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4856 u56 56) u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1557,(R (R Z5453 u36 36) u127 127),Z1557,Z1557⟩,⟨(R u44 Z2472 44),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3649,(R (R Z7333 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z779,(R (R (R Z4978 u78 78) u93 93) u127 127),Z779,Z779⟩,⟨Z1757,(R Z5542 u93 93),Z1757,Z1757⟩,⟨(R u54 Z2720 54),(R Z6136 u74 74),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R Z4002 u36 36),(R Z7779 u99 99),(R Z4002 u36 36),(R Z4002 u36 36)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4562,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1047,(R Z5273 u117 117),Z1047,Z1047⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5663 u36 36),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3231,Z6516,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),Z4779,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5380,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,(R Z5767 u127 127),Z2295,Z2295⟩,⟨Z3491,(R (R (R Z6994 u28 28) u92 92) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z609,Z4874,Z609,Z609⟩,⟨Z1606,(R Z5477 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2522 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3729,(R (R Z7448 u28 28) u92 92),Z3729,Z3729⟩⟩,⟨⟨Z811,(R (R (R (R Z4999 u36 36) u56 56) u78 78) u120 120),Z811,Z811⟩,⟨Z1863,(R (R Z5568 u93 93) u117 117),Z1863,Z1863⟩,⟨(R Z2848 u56 56),Z6216,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4096 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4301 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R Z5030 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1922 u117 117),(R (R Z5594 u36 36) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),Z6308,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4640 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R Z5310 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u57 Z2102 57),(R Z5693 u36 36),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨Z458,(R Z4809 u117 117),Z458,Z458⟩,⟨Z1361,(R (R Z5419 u36 36) u93 93),Z1361,Z1361⟩,⟨(R u126 Z2391 126),(R Z5795 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R (R (R Z7085 u28 28) u74 74) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4927 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6012,Z2610,Z2610⟩,⟨Z3830,(R (R Z7596 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4371 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1959,Z5619,Z1959,Z1959⟩,⟨(R u57 Z3029 57),Z6392,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5334 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5729 u56 56) u120 120),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3388,(R Z6732 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z538,(R Z4838 u36 36),Z538,Z538⟩,⟨(R (R Z1469 u30 30) u61 61),Z5435,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,(R Z5819 u117 117),Z2432,Z2432⟩,⟨Z3616,(R (R Z7192 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R Z4959 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R (R Z5524 u36 36) u93 93),Z1741,Z1741⟩,⟨Z2666,Z6080,Z2666,Z2666⟩,⟨Z3881,(R (R Z7736 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4468 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5249 u36 36),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1995 7),(R Z5642 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6460,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4744 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5360 u36 36) u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2243 44),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3447,(R (R (R Z6891 u28 28) u74 74) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u44 Z564 44),Z4860,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1574,Z5458,Z1574,Z1574⟩,⟨Z2489,Z5841,Z2489,Z2489⟩,⟨Z3665,(R (R Z7353 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨Z784,(R Z4982 u78 78),Z784,Z784⟩,⟨Z1761,(R (R Z5550 u93 93) u127 127),Z1761,Z1761⟩,⟨(R u54 Z2729 54),(R Z6168 u74 74),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R (R Z4038 u56 56) u120 120),Z7796,(R (R Z4038 u56 56) u120 120),(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4579 u56 56) u120 120),Z194,Z194⟩,⟨(R (R Z1073 u93 93) u117 117),Z5278,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2058,(R (R (R Z5669 u36 36) u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6540 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4785 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5390,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5773 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7003,Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z4880 u56 56) u120 120),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z7456,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R Z5006 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5573 u93 93) u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6240,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4112 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R (R Z5035 u78 78) u127 127),Z907,Z907⟩,⟨(R u54 Z1927 54),Z5598,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2962 121),(R Z6324 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4660 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),Z5317,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),(R (R (R Z5699 u36 36) u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z6648 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z464,(R Z4816 u93 93),Z464,Z464⟩,⟨Z1367,(R Z5423 u93 93),Z1367,Z1367⟩,⟨Z2404,(R (R Z5804 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3574,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4938 u78 78) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5511 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2614,(R Z6032 u74 74),Z2614,Z2614⟩,⟨Z3841,(R Z7615 u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4408 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5204 u117 117),Z961,Z961⟩,⟨(R Z1971 u118 118),Z5625,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z6410 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4724 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5340 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2194 44),(R (R Z5735 u56 56) u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3415,(R (R Z6754 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z544,(R Z4843 u36 36),Z544,Z544⟩,⟨(R u126 Z1539 126),(R Z5439 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2450 u127 127),(R Z5824 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3632,(R (R Z7254 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z754,(R Z4964 u78 78),Z754,Z754⟩,⟨Z1749,(R Z5534 u93 93),Z1749,Z1749⟩,⟨Z2700,(R Z6104 u74 74),Z2700,Z2700⟩,⟨Z3886,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4510 u36 36) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5262,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3195 126),Z6476,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4749 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5369 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2249 44),Z5755,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3454,(R (R Z6922 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R Z4865 u56 56) u120 120),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1584,(R Z5463 u127 127),Z1584,Z1584⟩,⟨(R Z2502 u108 108),(R (R Z5850 u56 56) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3690,Z7362,Z3690,Z3690⟩⟩,⟨⟨Z803,(R Z4989 u78 78),Z803,Z803⟩,⟨(R Z1787 u36 36),(R (R Z5558 u93 93) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6184,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4061 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4590,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨Z2074,(R Z5674 u36 36),Z2074,Z2074⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6560 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5395,Z1296,Z1296⟩,⟨Z2334,(R Z5778 u127 127),Z2334,Z2334⟩,⟨Z3521,(R (R (R Z7043 u28 28) u74 74) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4886 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R u54 Z2561 54),(R Z5960 u74 74),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3752,(R (R Z7526 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R (R Z6256 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4240 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R (R Z5017 u78 78) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6276,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,Z4602,Z247,Z247⟩,⟨Z1088,(R Z5299 u117 117),Z1088,Z1088⟩,⟨(R Z2081 u120 120),(R Z5681 u36 36),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,Z6580,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4796 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u92 92),(R (R Z5405 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2346,(R (R Z5786 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3546,(R Z7059 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4895 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1654 u92 92),(R (R Z5496 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2576,Z5980,Z2576,Z2576⟩,⟨Z3763,(R (R Z7588 u28 28) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4344,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5043 u78 78) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6352,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4672 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5326 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2140 44),(R (R Z5707 u36 36) u127 127),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3376,Z6680,Z3376,Z3376⟩⟩,⟨⟨Z517,(R Z4824 u93 93),Z517,Z517⟩,⟨(R Z1389 u92 92),(R (R (R Z5428 u56 56) u93 93) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2418,(R Z5810 u127 127),Z2418,Z2418⟩,⟨Z3595,(R (R (R Z7132 u28 28) u74 74) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R Z4945 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5516 u93 93),Z1712,Z1712⟩,⟨Z2635,Z6052,Z2635,Z2635⟩,⟨Z3861,(R (R Z7650 u28 28) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R Z5227 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z6428,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4735 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5349 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,(R Z5742 u127 127),Z2228,Z2228⟩,⟨Z3427,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u44 Z550 44),Z4852,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1554,(R Z5448 u36 36),Z1554,Z1554⟩,⟨(R u44 Z2459 44),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3644,Z7298,Z3644,Z3644⟩⟩,⟨⟨Z772,(R (R (R Z4975 u78 78) u93 93) u117 117),Z772,Z772⟩,⟨Z1754,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1754,Z1754⟩,⟨(R u84 Z2708 84),(R Z6124 u74 74),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3982,(R (R Z7766 u28 28) u92 92),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4554,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1038,Z5268,Z1038,Z1038⟩,⟨(R Z2024 u99 99),(R Z5656 u36 36),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3206 126),Z6500,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4774,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2261 44),Z5762,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3471,(R (R Z6961 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z603,Z4870,Z603,Z603⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5472 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R (R Z5860 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3710,(R (R Z7424 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4995 u36 36) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1856,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1856,Z1856⟩,⟨Z2836,Z6204,Z2836,Z2836⟩,(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4252 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5023 u78 78),Z897,Z897⟩,⟨Z1919,(R Z5589 u36 36),Z1919,Z1919⟩,⟨(R u121 Z2955 121),Z6296,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4624,Z270,Z270⟩,⟨Z1107,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1107,Z1107⟩,⟨(R u57 Z2089 57),(R (R (R Z5690 u36 36) u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩⟩,⟨⟨Z452,Z4800,Z452,Z452⟩,⟨Z1341,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2382 126),(R Z5792 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3551,(R (R (R Z7072 u28 28) u74 74) u92 92),Z3551,Z3551⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4902 u56 56) u120 120) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1658 u92 92),(R Z5502 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2602,Z5996,Z2602,Z2602⟩,⟨Z3823,(R (R Z7592 u28 28) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨Z943,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z943,Z943⟩,⟨Z1954,(R (R Z5614 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6368,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4692 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5330 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5715,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3384,Z6708,Z3384,Z3384⟩⟩,⟨⟨Z525,Z4830,Z525,Z525⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2427,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2427,Z2427⟩,⟨Z3613,(R (R Z7138 u74 74) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4951 u78 78) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1738 u36 36),(R (R Z5520 u93 93) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2663 u99 99),Z6068,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3868,(R (R Z7696 u28 28) u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4456 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1990 7),(R Z5637 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6448,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4741 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5354 u36 36),Z1182,Z1182⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5748 u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3443,(R (R Z6847 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨Z557,Z4857,Z557,Z557⟩,⟨Z1560,Z5455,Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5837 u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,Z7334,Z3651,Z3651⟩⟩,⟨⟨Z780,(R (R Z4979 u36 36) u78 78),Z780,Z780⟩,⟨Z1758,(R Z5543 u93 93),Z1758,Z1758⟩,⟨(R u54 Z2722 54),(R Z6140 u74 74),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4010,(R Z7780 u99 99),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4564,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1049,(R (R Z5274 u56 56) u120 120),Z1049,Z1049⟩,⟨(R Z2054 u56 56),(R Z5664 u36 36),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6524,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4781 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5381 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3498,(R (R Z6996 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4875 u127 127),Z615,Z615⟩,⟨Z1614,(R (R Z5478 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,(R (R Z7450 u28 28) u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5000 u36 36) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2849 u56 56),Z6224,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4104 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4302 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5031 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u117 117),(R (R (R Z5595 u36 36) u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z6312 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨Z1116,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1116,Z1116⟩,⟨(R u121 Z2112 121),(R (R (R Z5695 u36 36) u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,(R Z6632 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z459,(R (R Z4810 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z5420 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,⟨Z3569,(R (R (R Z7097 u28 28) u74 74) u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4933 u78 78) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5508 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u118 118),Z6020,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3833,(R Z7598 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4372 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z5056 u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1961,(R Z5621 u117 117),Z1961,Z1961⟩,⟨(R u57 Z3030 57),Z6400,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z5731 u127 127),Z2189,Z2189⟩,⟨Z3390,(R (R (R Z6738 u28 28) u74 74) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z540,(R Z4839 u36 36),Z540,Z540⟩,⟨(R (R Z1470 u30 30) u61 61),Z5436,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,(R (R Z5820 u56 56) u120 120),Z2434,Z2434⟩,⟨Z3618,(R (R Z7217 u28 28) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R Z4961 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R (R Z5527 u36 36) u93 93),Z1743,Z1743⟩,⟨Z2668,Z6084,Z2668,Z2668⟩,⟨Z3882,(R (R Z7739 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4478 u36 36),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5254 u36 36) u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1996 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6464,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4745 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5361 u36 36),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 Z2245 44),(R Z5752 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3449,(R Z6892 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨Z1577,Z5459,Z1577,Z1577⟩,⟨Z2495,(R Z5843 u117 117),Z2495,Z2495⟩,⟨Z3668,(R (R Z7359 u28 28) u92 92),Z3668,Z3668⟩⟩,⟨⟨Z790,(R Z4984 u78 78),Z790,Z790⟩,⟨Z1763,(R Z5551 u93 93),Z1763,Z1763⟩,⟨Z2735,Z6172,Z2735,Z2735⟩,⟨Z4042,(R Z7830 u99 99),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5281 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2061,(R Z5670 u36 36),Z2061,Z2061⟩,⟨(R u126 Z3302 126),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4786,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5391,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5775 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7008,Z3505,Z3505⟩⟩,⟨⟨Z623,Z4881,Z623,Z623⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5485 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R Z5007 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6244,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z5036 u78 78),Z908,Z908⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6328,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4662 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1126 u118 118),Z5319,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2121 121),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3359,(R Z6652 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4817 u93 93),Z493,Z493⟩,⟨Z1378,(R Z5424 u93 93),Z1378,Z1378⟩,⟨Z2407,Z5805,Z2407,Z2407⟩,⟨Z3575,(R (R (R Z7128 u28 28) u74 74) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4940 u36 36) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5512 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z6036,Z2619,Z2619⟩,⟨Z3854,Z7630,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5205 u56 56) u120 120),Z969,Z969⟩,⟨(R Z1974 u118 118),Z5626,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z6412 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5341,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2196 44),Z5736,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3420,Z6770,Z3420,Z3420⟩⟩,⟨⟨Z545,(R (R (R Z4846 u36 36) u56 56) u120 120),Z545,Z545⟩,⟨(R u126 Z1541 126),(R (R Z5440 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),(R (R Z5825 u56 56) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3633,(R (R Z7255 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z758,(R (R Z4965 u78 78) u127 127),Z758,Z758⟩,⟨Z1750,(R Z5535 u93 93),Z1750,Z1750⟩,⟨(R u84 Z2701 84),(R Z6108 u74 74),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z3898 u78 78),(R (R (R Z7752 u28 28) u92 92) u99 99),(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4518,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5264 u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2013 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3198 126),Z6484,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4750 u78 78) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2252 44),Z5756,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3456,Z6923,Z3456,Z3456⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4866,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1585,Z5465,Z1585,Z1585⟩,⟨(R Z2503 u108 108),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3691,Z7364,Z3691,Z3691⟩⟩,⟨⟨Z804,(R (R Z4990 u78 78) u127 127),Z804,Z804⟩,⟨(R Z1788 u36 36),(R Z5559 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6188,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4594,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5288 u117 117),Z1079,Z1079⟩,⟨(R Z2077 u120 120),(R (R Z5676 u36 36) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,(R (R Z6562 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),Z4790,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5396 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z5780 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3522,(R Z7050 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4888 u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1641,(R Z5490 u117 117),Z1641,Z1641⟩,⟨Z2564,Z5964,Z2564,Z2564⟩,⟨Z3754,(R (R Z7528 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z854 65),(R Z5012 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5580 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6260,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4242 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,(R (R Z5586 u93 93) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2950 121),Z6284,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,Z4604,Z267,Z267⟩,⟨Z1103,(R (R Z5300 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2082 u120 120),(R (R (R Z5684 u36 36) u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3322,Z6584,Z3322,Z3322⟩⟩,⟨⟨(R Z436 u74 74),Z4797,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1337 u74 74) u92 92),(R (R Z5409 u56 56) u120 120),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2347,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2347,Z2347⟩,⟨Z3547,(R (R Z7061 u74 74) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z657,Z4896,Z657,Z657⟩,⟨(R Z1655 u92 92),(R Z5498 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u54 Z2579 54),Z5984,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3764,(R (R Z7589 u28 28) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1940 54),Z5609,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6356,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4682 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5327 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2151 44),Z5708,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3378,Z6684,Z3378,Z3378⟩⟩,⟨⟨Z519,(R (R Z4825 u93 93) u127 127),Z519,Z519⟩,⟨(R Z1390 u92 92),(R Z5429 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2420,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2420,Z2420⟩,⟨Z3596,(R (R (R Z7134 u28 28) u74 74) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R Z4946 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u36 36),(R (R Z5517 u93 93) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2660 u99 99),Z6056,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3862,(R (R Z7692 u28 28) u92 92),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4434,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1003 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1984 7),(R Z5634 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),Z6432,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4737 u78 78) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5744 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3428,(R (R Z6843 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z551,Z4853,Z551,Z551⟩,⟨Z1555,(R (R Z5450 u36 36) u117 117),Z1555,Z1555⟩,⟨(R u44 Z2461 44),(R (R Z5834 u117 117) u127 127),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3645,(R Z7300 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z774,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z774,Z774⟩,⟨Z1755,(R Z5540 u93 93),Z1755,Z1755⟩,⟨(R u84 Z2712 84),(R Z6128 u74 74),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3986,(R (R Z7767 u28 28) u92 92),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4556,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨Z2030,(R (R Z5659 u36 36) u117 117),Z2030,Z2030⟩,⟨(R u126 Z3209 126),(R Z6508 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4775,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5765 u56 56) u120 120),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3472,Z6976,Z3472,Z3472⟩⟩,⟨⟨Z605,Z4871,Z605,Z605⟩,⟨(R Z1604 u127 127),Z5473,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R (R Z7434 u28 28) u92 92),Z3713,Z3713⟩⟩,⟨⟨Z809,(R (R Z4996 u36 36) u78 78),Z809,Z809⟩,⟨Z1857,(R Z5564 u93 93),Z1857,Z1857⟩,⟨Z2839,(R Z6208 u99 99),Z2839,Z2839⟩,(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z5025 u78 78) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1920 u117 117),(R Z5590 u36 36),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z6300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,Z4632,Z292,Z292⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z5691 u36 36),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z6604 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z453,Z4802,Z453,Z453⟩,⟨Z1355,(R Z5417 u127 127),Z1355,Z1355⟩,⟨(R u126 Z2386 126),(R (R Z5793 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R Z7073 u74 74),Z3563,Z3563⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4921 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1659,Z1659⟩,⟨(R Z2607 u118 118),(R Z6004 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3824,(R (R Z7594 u28 28) u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4368 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R (R Z5052 u78 78) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1955,Z5615,Z1955,Z1955⟩,⟨(R u57 Z3021 57),(R Z6376 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4698 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5332 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5717,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3385,Z6712,Z3385,Z3385⟩⟩,⟨⟨Z529,(R (R Z4835 u56 56) u120 120),Z529,Z529⟩,⟨Z1461,Z5433,Z1461,Z1461⟩,⟨Z2428,(R Z5816 u127 127),Z2428,Z2428⟩,⟨Z3614,(R Z7139 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R Z4956 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R (R Z5522 u36 36) u93 93),Z1739,Z1739⟩,⟨(R Z2664 u99 99),Z6072,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3875,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4464,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1012 84),(R Z5247 u36 36),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3118 u108 108),Z6452,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4742 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z5355 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5749 u117 117) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3445,(R Z6884 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u44 Z559 44),(R Z4858 u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1566,Z5456,Z1566,Z1566⟩,⟨Z2482,(R Z5839 u117 117),Z2482,Z2482⟩,⟨Z3661,Z7337,Z3661,Z3661⟩⟩,⟨⟨Z782,(R Z4980 u78 78),Z782,Z782⟩,⟨Z1759,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1759,Z1759⟩,⟨(R u54 Z2723 54),(R Z6152 u74 74),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4014,(R Z7781 u99 99),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4566,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1070 u93 93),Z5275,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5665 u36 36),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6532,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R (R Z5771 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3500,(R (R Z6999 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z618,Z4876,Z618,Z618⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5480 u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),(R Z5868 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R (R Z7451 u28 28) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z817 1),(R Z5004 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5570 u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2850 u56 56),Z6232,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,(R Z5596 u36 36),Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z6316,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4646 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1119,(R Z5312 u127 127),Z1119,Z1119⟩,⟨(R u121 Z2115 121),(R Z5696 u36 36),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,(R Z6636 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z460,(R Z4812 u127 127),Z460,Z460⟩,⟨(R Z1364 u28 28),(R Z5421 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R (R Z5799 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3570,(R Z7098 u74 74),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1677 1),(R (R Z5509 u36 36) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2612 u118 118),Z6024,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3835,Z7603,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4390 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z5197,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,(R (R Z5622 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z6404,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4720 u117 117) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5338 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2190 44),Z5732,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3412,(R (R Z6741 u74 74) u99 99),Z3412,Z3412⟩⟩,⟨⟨Z541,(R Z4840 u36 36),Z541,Z541⟩,⟨(R (R Z1471 u30 30) u61 61),Z5437,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z5821,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3619,(R (R Z7248 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4962 u78 78) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R (R (R (R Z5529 u36 36) u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨Z2695,Z6092,Z2695,Z2695⟩,⟨Z3883,(R (R Z7740 u28 28) u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4502 u36 36) u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1997 7),(R Z5646 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6468 u99 99),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4746 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5366,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u44 Z2246 44),Z5753,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3451,(R (R Z6894 u74 74) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4862,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1578,(R Z5460 u117 117),Z1578,Z1578⟩,⟨Z2500,(R (R Z5844 u56 56) u120 120),Z2500,Z2500⟩,⟨Z3670,(R (R Z7360 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨Z791,(R Z4985 u78 78),Z791,Z791⟩,⟨Z1764,(R (R Z5555 u93 93) u117 117),Z1764,Z1764⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6176,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4046 u127 127),(R Z7831 u99 99),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4586 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5282 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2067,(R (R Z5671 u36 36) u127 127),Z2067,Z2067⟩,⟨(R u126 Z3303 126),(R (R Z6548 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4787 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5392,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5776 u56 56) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,(R Z7037 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z625,(R Z4882 u127 127),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,(R (R Z7491 u28 28) u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5008 u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u108 108),(R (R Z5576 u93 93) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6248,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4332,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5037 u78 78),Z909,Z909⟩,⟨(R u54 Z1930 54),Z5602,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2964 121),Z6332,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4664 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),Z5320,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2123 121),(R (R (R Z5704 u36 36) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3372,Z6656,Z3372,Z3372⟩⟩,⟨⟨Z503,(R Z4818 u93 93),Z503,Z503⟩,⟨Z1384,(R Z5425 u93 93),Z1384,Z1384⟩,⟨Z2413,(R Z5806 u127 127),Z2413,Z2413⟩,⟨Z3589,(R (R (R Z7129 u28 28) u74 74) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z4941 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5513 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6040,Z2620,Z2620⟩,⟨Z3858,Z7631,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z5218 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1975 u118 118),(R (R Z5629 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3047 121),Z6416,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4730 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5342,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2197 44),(R Z5739 u117 117),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3422,(R (R Z6783 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z546,(R Z4847 u36 36),Z546,Z546⟩,⟨(R u126 Z1544 126),Z5441,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2452 u127 127),(R Z5828 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,(R Z7258 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z765,(R (R Z4968 u78 78) u93 93),Z765,Z765⟩,⟨Z1751,(R Z5536 u93 93),Z1751,Z1751⟩,⟨(R u84 Z2702 84),(R Z6112 u74 74),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3922,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3922,Z3922⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4542 u56 56) u120 120),Z141,Z141⟩,⟨Z1023,(R (R Z5265 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3199 126),Z6488,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4768,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),Z5371,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 Z2254 44),(R (R Z5758 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3458,(R Z6925 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R Z4867 u127 127),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨(R Z1600 u93 93),(R Z5469 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2504,(R Z5852 u127 127),Z2504,Z2504⟩,⟨Z3694,Z7367,Z3694,Z3694⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4992 u36 36) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1789 u36 36),(R Z5560 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6192,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4595,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),(R (R Z5289 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2078,(R (R (R Z5677 u36 36) u56 56) u120 120),Z2078,Z2078⟩,⟨Z3318,(R (R Z6568 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),Z4791,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5400 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z5781,Z2339,Z2339⟩,⟨Z3524,(R Z7051 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4891 u56 56) u120 120),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1646,(R (R Z5491 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u54 Z2567 54),Z5968,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3756,(R (R Z7529 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5013 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6264,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33583 ok33583)
