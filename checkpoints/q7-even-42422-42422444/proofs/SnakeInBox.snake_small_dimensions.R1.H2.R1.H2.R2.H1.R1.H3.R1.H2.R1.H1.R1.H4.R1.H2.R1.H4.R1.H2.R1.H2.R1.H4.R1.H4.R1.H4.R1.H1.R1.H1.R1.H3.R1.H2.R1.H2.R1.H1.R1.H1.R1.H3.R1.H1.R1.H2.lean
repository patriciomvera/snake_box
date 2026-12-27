import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 882806691967041556) (lf 90117)) (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 9150566950839874437184) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 138001058709546) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 352267) (lf 98965375500340) (lf 936833390257373210) (lf 352267)) (node (lf 1044931881714614408) (lf 8412535051706494795828) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 123159530176596) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 666607513789169672) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 14362402902) (lf 1044936280431722544) (lf 1204243)) (node (lf 1369129474381430800) (lf 1008906378532044854) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 1103472077786349576) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277077) (lf 936849886690279432) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 100066027552796) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 1116998268757737530) (lf 12953526453) (lf 12953526453)) (node (lf 193520556703776) (lf 1130496975025029142) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440961) (lf 8560081960708442816524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138823) (lf 774704907143184412) (lf 693636808134836246) (lf 1138823)) (node (lf 15369281699) (lf 100067101294636) (lf 15369281699) (lf 15369281699)) (node (lf 954875284410613892) (lf 1116998268758081600) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833839) (lf 1130517867491098672) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 4832313355) (lf 104465953177632) (lf 112710479093893)) (node (lf 95668988559498) (lf 8412580087702768582708) (lf 95668988559498) (lf 95668988559498)) (node (lf 990906280989720716) (lf 126458199326806) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105595) (lf 6124994647185017716744) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 15301640203) (lf 114361557975110) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 9150449851752004452406) (lf 12282405043) (lf 12282405043)) (node (lf 1540295949585793046) (lf 1103496267042521096) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3490077) (lf 5682263784414951669772) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1117009263874179130) (lf 12685058205) (lf 12685058205)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 8781587004781436207116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 828753600967917590) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 1116987273641525292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1035953265466703944) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1130514569895690302) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1008911878707740736) (lf 1071971067906097184) (lf 1187975)) (node (lf 103915460010125) (lf 8265096207105371308084) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 14630600794) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303889002688) (lf 7674539163777948139528) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117110136283269) (lf 1106046) (lf 8560199085085080240196) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 963870382929657910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 190221619118106) (lf 1130511268005314572) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309863) (lf 6493929530858903093260) (lf 3309863) (lf 3309863))) (node (node (lf 990895282651824268) (lf 918820093004709916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105565935550622) (lf 15301640250) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 138001863180320) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 7010456383720266088468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1044936278686892054) (lf 1105927)) (node (lf 15637815463) (lf 1026915280154820652) (lf 15637815463) (lf 15637815463)) (node (lf 99739700883462732043010058) (lf 1008918473831350348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 1103496271471706186) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 9060728904) (lf 1071957877524906022) (lf 2214731789)) (node (lf 7449600047) (lf 1026919678201331764) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 15301853284) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 828753600028393480) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 8412526031313100505116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1035927978309894198) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101288655) (lf 1130500273425743892) (lf 15101288655) (lf 15101288655)) (node (lf 3522869) (lf 76970511826956) (lf 3522869) (lf 3522869))) (node (node (lf 6509830175) (lf 8486484144393913319452) (lf 6509830175) (lf 6509830175)) (node (lf 869299194305118384) (lf 8265060184905422045248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365787996386) (lf 1103509463061299236) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391851) (lf 7674584206371291693076) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 1044936278552674324) (lf 155659)) (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1130514568553513002) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 98964502642699) (lf 936849887898239002) (lf 1400971)) (node (lf 1400875) (lf 819754096684089396) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 125358553464916) (lf 5167947789) (lf 5167947789)) (node (lf 2039929) (lf 6493920521460625080328) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1071953475719970864) (lf 1812127763)) (node (lf 12953460909) (lf 12214288438) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 1130496974085505032) (lf 14295916741) (lf 14295916741)) (node (lf 3277079) (lf 855758700689211400) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998273120780468) (lf 7114129466) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2105569) (lf 1130507970141470742) (lf 2105569) (lf 2105569)) (node (lf 3178821) (lf 909828289194442764) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 810733704162213916) (lf 792716001010778134) (lf 1204363)) (node (lf 11611185285) (lf 1026915279751823404) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839556) (lf 1116998269160849472) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040902862) (lf 138001461477438) (lf 16040902862) (lf 16040902862))) (node (node (lf 7526974222789667537028) (lf 119852807700491) (lf 127555697704992) (lf 7526974222789667537028)) (node (lf 3288703019) (lf 9150449850652492824628) (lf 3288703019) (lf 3288703019)) (node (lf 7449747535) (lf 14362329174) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 7010438362724686807048) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122323) (lf 126453166194790) (lf 1044946176573243466) (lf 46732801122323)) (node (lf 12282388627) (lf 12214403126) (lf 12282388627) (lf 12282388627)) (node (lf 15101255893) (lf 1130534357481406472) (lf 15101255893) (lf 15101255893)) (node (lf 3244321) (lf 6272559594774731063308) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 864776897476165660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 117656200593466) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 137999044624410) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 6493929535256949604372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 10470088732) (lf 8781397859094644441110) (lf 4630814725)) (node (lf 12282290339) (lf 112161729380396) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 868424) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056439) (lf 134703328313412) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 882806693040783396) (lf 1302667)) (node (lf 846771849111306380) (lf 116560312827956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396576851988690042896) (lf 8486529217773582450784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3219847) (lf 101164196823048) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 7084324429206577840156) (lf 1044949469739221062) (lf 954862087049461892)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1130517865075179532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244331) (lf 8559964867118130970636) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 15435874362) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 138004279394336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408225) (lf 747678904554356756) (lf 3408225) (lf 3408225)))) (node (node (node (lf 581639) (lf 98965106786356) (lf 882787995034877974) (lf 581639)) (node (lf 12416589989) (lf 1116987273641803820) (lf 12416589989) (lf 12416589989)) (node (lf 113813212455107) (lf 125358016593996) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523817079) (lf 1103509466014089296) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 112159515033676) (lf 8560226090190170095654) (lf 3288473609)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 15436071014) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 9150395794262824747036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602703) (lf 1130511268542185492) (lf 14698602703) (lf 14698602703)) (node (lf 3359035) (lf 7674584201973245181964) (lf 3359035) (lf 3359035))) (node (node (lf 6510092321) (lf 8486511165991677591580) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231119024) (lf 8412670166292385923136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365787996326) (lf 1130500274633703462) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3285391) (lf 747678906701889556) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 8560145015501272629268) (lf 548883)) (node (lf 55528894341157) (lf 810742498040643628) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1026926275271098432) (lf 117111747289283) (lf 117111747289283)) (node (lf 876589) (lf 1130534359763107882) (lf 876589) (lf 876589))) (node (node (lf 80999653353768227677749252) (lf 954863182198259723) (lf 792724797103849504) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1008905279020417076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 136353669906516) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924200) (lf 666607516339306504) (lf 25233924200) (lf 25233924200))) (node (node (lf 10403094675) (lf 14630469639) (lf 936853188446388286) (lf 10403094675)) (node (lf 864788446912544912) (lf 7822284278442500816950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 138001058430984) (lf 14295802005) (lf 14295802005)) (node (lf 3490073) (lf 8560172030501967134728) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 1026906483658801180) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 981896874993221690) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7453340366678639755276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 85770967253020) (lf 936831191234117654) (lf 1597587)) (node (lf 15369281669) (lf 864785691287486508) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 112158642372680) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407076245678) (lf 16845832262) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 1105978) (lf 936856480001851424) (lf 253969)) (node (lf 3288703013) (lf 12080185396) (lf 3288703013) (lf 3288703013)) (node (lf 14027448523) (lf 9150593986731289870426) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 7674521149379438624776) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 868359) (lf 882809985267433534) (lf 46732801187861)) (node (lf 169328347856932) (lf 918834386655871030) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354475983060) (lf 1130488178260787212) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 963856087936204828) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705591) (lf 119853881704506) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474425509) (lf 1130534358689366042) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490133) (lf 7453160227091591118868) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 819749693805658123) (lf 7674638250666331865110) (lf 13221568645)) (node (lf 15503646887) (lf 116559775957036) (lf 15503646887) (lf 15503646887)) (node (lf 12101532526851584983048) (lf 136347898544200) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2056419) (lf 1103509465208782916) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 116557292929096) (lf 1071946878650204196) (lf 1433735)) (node (lf 3288719399) (lf 8412697181293080428596) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 126458870415456) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293443) (lf 909801896485847048) (lf 3293443) (lf 3293443))) (node (node (lf 3691175955) (lf 774704904928591900) (lf 3691175955) (lf 3691175955)) (node (lf 65424633159703) (lf 8486511180285328752694) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 1130488178797658132) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 6493947545257412608012) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 16643981370) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 1130500274499485732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539297) (lf 855765297221861396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 954862086377865268) (lf 1071939182068809750) (lf 1122313)) (node (lf 15637880997) (lf 819754092120686644) (lf 15637880997) (lf 15637880997)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800679) (lf 1130534363923857512) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 981901273039798283) (lf 936849888971980842) (lf 5436219409)) (node (lf 12819226791) (lf 12080627764) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 16644030584) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 7674611221371986198536) (lf 3293453) (lf 3293453))) (node (node (lf 2214764553) (lf 819740898920677404) (lf 2214764553) (lf 2214764553)) (node (lf 9076653869361651826838) (lf 954868679756480570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159933796510) (lf 1130517865612050452) (lf 123159933796510) (lf 123159933796510)) (node (lf 3506491) (lf 747674508655378444) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 8412679173491640680512) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 137999849930790) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 7453250299084138692628) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 117656804573195) (lf 1044916484390305812) (lf 1138821)) (node (lf 10773348927598900822020) (lf 819749695013699628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1035933474525855808) (lf 117111747289221) (lf 117111747289221)) (node (lf 1639368545190641708) (lf 134701986136112) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 95118293082253) (lf 12214255627) (lf 855780690384781344) (lf 95118293082253)) (node (lf 96218878664867) (lf 7527136372163099492404) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989769924) (lf 8486529212276024311894) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249018041) (lf 8781316786604770230280) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 15033171979) (lf 909834889216999492) (lf 12013723795)) (node (lf 3557187619) (lf 8412580088802280210486) (lf 3557187619) (lf 3557187619)) (node (lf 65426780905495) (lf 134699301781512) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 1071931485487415304) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 85770363158556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 112158642372666) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 137999044313114) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 1044912086343794700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 738672806958759958) (lf 872488965)) (node (lf 125906229436549) (lf 105564659515436) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 1008926169741606984) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 134705745166440) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 136348770959418) (lf 127550328717344) (lf 385055)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1026940570264436826) (lf 16040714443) (lf 16040714443)) (node (lf 210015244697662) (lf 828747002958528520) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 117110136283283) (lf 9329164394) (lf 8781587032269226901566) (lf 117110136283283)) (node (lf 99517816152213) (lf 8265096208204882935862) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644833492) (lf 1130496974353940492) (lf 16644833492) (lf 16644833492)) (node (lf 3162407) (lf 8559955859918876213260) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 1116978477548503068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691372719) (lf 15033172026) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099005867797004452) (lf 138000520839200) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490135) (lf 693635708623208468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 963864884028997643) (lf 882806692101259286) (lf 11074183301)) (node (lf 11208532105) (lf 981879285223211052) (lf 11208532105) (lf 11208532105)) (node (lf 50033081278531) (lf 117661435084876) (lf 50033081278531) (lf 50033081278531)) (node (lf 1859763) (lf 138002668585030) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 125353386082376) (lf 101166210400294) (lf 1695919)) (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 126459138850916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 828752500516749320) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 7084360458003596869660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 125356540198966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 1103473178103300116) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413))) (node (node (lf 1302679) (lf 963856089278496796) (lf 1302679) (lf 1302679)) (node (lf 141300197744825) (lf 1008911876090298432) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608643239) (lf 137999715713060) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457383) (lf 1044916484389994516) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79174032212100) (lf 1008905281637974068) (lf 101165404782618) (lf 79174032212100)) (node (lf 15637815433) (lf 7822239241346715402292) (lf 15637815433) (lf 15637815433)) (node (lf 981897982089117834) (lf 8265123246295321624660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 630578716770140168) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 14227767307) (lf 8781695107665167712298) (lf 11879456905)) (node (lf 1450033) (lf 918834384642457654) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7674638242969750470664) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 1026926274868150330) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 7453250294686092181516) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 1026906485403975708) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 963875881829974080) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 1103509463195516966) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 7674638249566820237332) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 101165002440724) (lf 155653)) (node (lf 12013887651) (lf 10470015004) (lf 12013887651) (lf 12013887651)) (node (lf 1017928978064244931) (lf 981890280339488832) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449960523) (lf 1130507971483648042) (lf 7449960523) (lf 7449960523))) (node (node (lf 614411) (lf 12080701492) (lf 828753601236353050) (lf 614411)) (node (lf 1044936279761125512) (lf 8486322028001467220020) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 42336231399437) (lf 1008922873220038740) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 6051198663690790535176) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 14362001419) (lf 1071957878195994672) (lf 1543675923)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1130493675550572552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 1044936277747367944) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 819740902544556060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 105561572507706) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 1130500273559961622) (lf 1843421) (lf 1843421)) (node (lf 3506497) (lf 8781442889593360089100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204359) (lf 810733698323546119) (lf 828747003898052630) (lf 1204359)) (node (lf 125905692565667) (lf 819749698637578284) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 105561572851776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 1130531061630828592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 116553870163979) (lf 107764488110112) (lf 112711552835717)) (node (lf 1417261) (lf 8486367063997741006900) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1035945570495938646) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 6272568599774962565128) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 15301959780) (lf 127555697705030) (lf 1220629)) (node (lf 12148170915) (lf 864791192469504054) (lf 12148170915) (lf 12148170915)) (node (lf 1761491) (lf 1130517864806744072) (lf 1761491) (lf 1761491)) (node (lf 3522845) (lf 666609712812425228) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 116556688949306) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 138001058578458) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 8781695091172493295628) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630618117) (lf 1035913685262712860) (lf 747680006213517334) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 94566456295468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 15301640264) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056437) (lf 1130517868430622782) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 105560230330379) (lf 828753601907441700) (lf 1302673)) (node (lf 846773498580123812) (lf 8412670159695316156468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 136354072559706) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 738665108095631368) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 1032203) (lf 8560226106682844512324) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 117659958689846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558295504352788506) (lf 137998105100300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 828744804203675660) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 105565935485086) (lf 1117018059967332410) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029942616135) (lf 16844898336) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 693635711173345300) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 11543863340) (lf 1071957876451164182) (lf 73735)) (node (lf 12416508041) (lf 125355869110316) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1008918475173527628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 1130517869235929162) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 963882476215304203) (lf 8560172046994641551398) (lf 3288473613)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1117018060370149476) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529))) (node (node (lf 963857191810515078) (lf 8486313007608072929308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 12214681654) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101288607) (lf 134702523645972) (lf 15101288607) (lf 15101288607)) (node (lf 3359031) (lf 909804095509102604) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 119857237147676) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545776) (lf 112163071557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 1130531060825522212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457387) (lf 8781388850795878055956) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 1071957876316946452) (lf 286731)) (node (lf 29140078338083) (lf 7822230229749414133804) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164155175485482) (lf 1130517867088445482) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 864791193073483830) (lf 7674701303260138422298) (lf 1663115)) (node (lf 32438747504683) (lf 864790088797077556) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 1026937271729553492) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307161192) (lf 828743704423596040) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3422740499) (lf 1026940568519524363) (lf 8781695110963702595632) (lf 3422740499)) (node (lf 11879686289) (lf 1116992771199549494) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 1103478674856214536) (lf 14295916693) (lf 14295916693)) (node (lf 3293463) (lf 7674701293364533772296) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 954848888547131420) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115755) (lf 589882) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248821457) (lf 1130511268676403222) (lf 17248821457) (lf 17248821457)) (node (lf 3195205) (lf 936849886958714892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 85765799510027) (lf 101165136347158) (lf 1335435)) (node (lf 15369347237) (lf 94565114003500) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 1026932871938015304) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040902830) (lf 134703329247300) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 119856096297018) (lf 130854232637472) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1117010363788755030) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 7231799291609604079624) (lf 2105533) (lf 2105533))) (node (node (lf 3557007381) (lf 15435874315) (lf 1044949475108126800) (lf 3557007381)) (node (lf 819754100241744018) (lf 100064014434358) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711868629) (lf 1103463281961631756) (lf 16711868629) (lf 16711868629)) (node (lf 3277089) (lf 6493920523659648335884) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 105563585773596) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 1008926169741606970) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 1130514567479771162) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 828744804740546580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 828755799991205910) (lf 9463472261)) (node (lf 15503515811) (lf 9150503889449974857772) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 136347495776328) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 138001863196740) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 101166076182564) (lf 1433739)) (node (lf 846773498580074636) (lf 9150539922645040398388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502292496) (lf 1026943867457142880) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227907) (lf 855758700152094728) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 774704902646890524) (lf 1071984262045827142) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 8486484158687564480566) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 1103509461450686476) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 8781325796003048243212) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 8486457122796149047324) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 126452293746746) (lf 35738356162593) (lf 35738356162593)) (node (lf 56631493189671) (lf 138004682096672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 765693303332274196) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122439) (lf 918833289358835764) (lf 7674728322658879438870) (lf 1122439)) (node (lf 11879620745) (lf 94566456573996) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 126457528238156) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 1130531063778312272) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 13691314252) (lf 8781695105466144456742) (lf 5435957257)) (node (lf 11745452199) (lf 12080463924) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1117019159881777254) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 8781397851398063046664) (lf 3195149) (lf 3195149))) (node (node (lf 2214780949) (lf 810733703289798684) (lf 2214780949) (lf 2214780949)) (node (lf 9076653869361651925158) (lf 12214845494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602655) (lf 134700107087892) (lf 14698602655) (lf 14698602655)) (node (lf 3391803) (lf 6272640659568023879692) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919820304) (lf 1008892085552283676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620096901296) (lf 116561118134336) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108016365720846502) (lf 138001058676774) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 7674593213570546450452) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 882786895523250196) (lf 548899)) (node (lf 55528894275589) (lf 98967589650476) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 125357211287616) (lf 125907840311491) (lf 125907840311491)) (node (lf 827469) (lf 134702523875376) (lf 827469) (lf 827469))) (node (node (lf 81000833945388945089052676) (lf 981884783385329718) (lf 101166210138144) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 12080070708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 14228111444) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130793) (lf 7453151213295266594824) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 119855828156506) (lf 1044939579503476798) (lf 12013707411)) (node (lf 1466419) (lf 7896071254737473241142) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1130507969201946632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522841) (lf 909801896486158344) (lf 3522841) (lf 3522841))) (node (node (lf 8043492070650799079562) (lf 85769020981276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814563866) (lf 1035940071326974010) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 1130517865746268182) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 7674701295563557027852) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1044917583901622294) (lf 1597603)) (node (lf 99517413499013) (lf 7896071249239915102252) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 14227767368) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 138002266783818) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 475147) (lf 1044942872669356064) (lf 385041)) (node (lf 3020201997) (lf 1116991671688036404) (lf 3020201997) (lf 3020201997)) (node (lf 1712335) (lf 8486529214475047567450) (lf 1712335) (lf 1712335)) (node (lf 1153058959936684220) (lf 8559964864919107715080) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 83418980840616371454885892) (lf 868363) (lf 7674728344649111994430) (lf 83418980840616371454885892)) (node (lf 169328347856916) (lf 112162400469046) (lf 169328347856916) (lf 169328347856916)) (node (lf 15034138836) (lf 137998104789004) (lf 15034138836) (lf 15034138836)) (node (lf 3227941) (lf 666609715362562060) (lf 3227941) (lf 3227941))) (node (node (lf 103914386137229) (lf 1008892084880998428) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705567) (lf 14630469690) (lf 69823216705567) (lf 69823216705567)) (node (lf 125909316706469) (lf 137999715434528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 7674521155976508391444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 918828891312324652) (lf 8560081966206000955414) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8412670172889455689804) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 117656804573256) (lf 828759099599880230) (lf 1695879)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751244) (lf 15033253984) (lf 123159329751244) (lf 123159329751244)) (node (lf 3318163) (lf 936823494652723208) (lf 3318163) (lf 3318163))) (node (node (lf 5838659603) (lf 94568469331996) (lf 5838659603) (lf 5838659603)) (node (lf 11437260579116744491030) (lf 123157516910646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 137998641659924) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 828747003226963980) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 954848891365916700) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 1032250) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798886) (lf 134702523777060) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 81368558338068) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899086345) (lf 963869282075574283) (lf 8560226081394077073430) (lf 4899086345)) (node (lf 15637717129) (lf 7084369478396991160372) (lf 15637717129) (lf 15637717129)) (node (lf 927853687049044106) (lf 136353133035596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800663) (lf 5460866824533992112136) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731940489) (lf 1026937269984591883) (lf 1044936280029069354) (lf 9731940489)) (node (lf 16040452263) (lf 1116991672091082804) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1103458883646619656) (lf 14698602707) (lf 14698602707)) (node (lf 3326221) (lf 828759097586614280) (lf 3326221) (lf 3326221))) (node (node (lf 153933775552532) (lf 7527091322972686172188) (lf 153933775552532) (lf 153933775552532)) (node (lf 9076653868811560468630) (lf 963875879145439290) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159933730974) (lf 1103509461987557396) (lf 123159933730974) (lf 123159933730974)) (node (lf 3522875) (lf 7453232280287582666764) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 7674611227969055965204) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1071938082557181972) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 7527091331768779194412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 126456722931776) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 138000521019440) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 96761721258016) (lf 112710479126669)) (node (lf 783720904639398026) (lf 7822284277342989189172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 1026938369899003990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016057) (lf 5682272789415183171592) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 936856486981271620) (lf 14161207443)) (node (lf 3557187603) (lf 8486367065097252634678) (lf 3557187603) (lf 3557187603)) (node (lf 1540295949585891398) (lf 137997836664840) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3293467) (lf 7674755336560062316552) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 864776895194464284) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 981901273039798330) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130493676758532122) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1071933684510670860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 963856091224653852) (lf 7674584207470803320854) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 864785694911365164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 14630469704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 138004280049768) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 105562176553024) (lf 130849266253856) (lf 647199)) (node (lf 103915460059277) (lf 918833288486420532) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 1035947768177016922) (lf 1958095) (lf 1958095)) (node (lf 17249018081) (lf 7010456377123196321800) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516339626117) (lf 16644104312) (lf 936856480001867844) (lf 99516339626117)) (node (lf 103916265447573) (lf 116560447045686) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 8781316788803793485836) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873428) (lf 85770363273244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691372703) (lf 1117015860944044090) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003056068993060733092) (lf 16443179040) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359067) (lf 6125012668180596998164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 101165136658454) (lf 13221666949)) (node (lf 15637733541) (lf 8412724198492798189612) (lf 15637733541) (lf 15637733541)) (node (lf 58829174300739) (lf 963882478899740748) (lf 58829174300739) (lf 58829174300739)) (node (lf 1728691) (lf 134705744511046) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 126452897726536) (lf 909828290939273254) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 123157382692916) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 15301689444) (lf 123159329751184) (lf 123159329751184)) (node (lf 3514795) (lf 738665110377365512) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 7896017197248293535772) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 1026920779055136822) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 7674539165976971395084) (lf 3391797) (lf 3391797))) (node (node (lf 1564831) (lf 117658213859356) (lf 1564831) (lf 1564831)) (node (lf 141300197744817) (lf 12885491776) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 1130514568150859812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506535) (lf 6493992585651732906004) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1138699) (lf 1026919677798285323) (lf 855768595756744730) (lf 1138699)) (node (lf 15637880969) (lf 7896026217641687826484) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 119860995244116) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 116557293273172) (lf 882806693846089776) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 954863182198292534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687))) (node (node (lf 50029859676187) (lf 8412535038512355262492) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526455) (lf 1035933474257109050) (lf 12953526455) (lf 12953526455)) (node (lf 23623114832) (lf 137998775877654) (lf 23623114832) (lf 23623114832)) (node (lf 3350935) (lf 828759097855049740) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 1035913683316555804) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 8265123235300205346880) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 1130531060959739942) (lf 15638257893) (lf 15638257893)) (node (lf 3424633) (lf 8560081965106489327636) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 909828289731313684) (lf 286725)) (node (lf 15235113123) (lf 7084360466799689891884) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 1130511270018580522) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155211) (lf 12080021515) (lf 828755800259641370) (lf 1155211)) (node (lf 1044936280432230536) (lf 819754095341912116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 7674701315354766327856) (lf 1812111379)) (node (lf 106114751783085) (lf 1035927976698921014) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1103473177297993736) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 1071957875511640072) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 864776894657544220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 119852807815226) (lf 16711622837) (lf 16711622837)) (node (lf 15101305041) (lf 134702523662358) (lf 15101305041) (lf 15101305041)) (node (lf 3522881) (lf 882806691430170636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 810733703893778460) (lf 7010456384819777716246) (lf 1335431)) (node (lf 125906229436579) (lf 864785690750566444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 136352327729216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 1130534360165761072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 117653516009483) (lf 12348604448) (lf 112711552966797)) (node (lf 26941055131685) (lf 864790091615698996) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 14362165334) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 6493929528659879837704) (lf 2056381) (lf 2056381))) (node (node (lf 3556941843) (lf 1117018060974129252) (lf 130854232637510) (lf 3556941843)) (node (lf 12148170899) (lf 981884780365283382) (lf 12148170899) (lf 12148170899)) (node (lf 2023639) (lf 1103509461182251016) (lf 2023639) (lf 2023639)) (node (lf 3178785) (lf 6051198665889813790732) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 8412580074508629049372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 1026938369496236090) (lf 1564735) (lf 1564735)) (node (lf 6778806309) (lf 1130507970409906202) (lf 6778806309) (lf 6778806309)) (node (lf 3211601) (lf 5682272796012252938260) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 7674593214670058078230) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8412634126500250615852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1117018059967332424) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 1130531062570352702) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 12886007872) (lf 828755800930730020) (lf 1433745)) (node (lf 792728653582860428) (lf 8486457135990288580660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 14630764634) (lf 53331750363153) (lf 53331750363153)) (node (lf 3187075) (lf 747672307484590088) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 6641602571436743295004) (lf 8781695121958818873412) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 963870384271835190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569883) (lf 1130514566540247052) (lf 14698569883) (lf 14698569883)) (node (lf 3162411) (lf 675616914617319436) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 125352782102586) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616103) (lf 138002265882656) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 7453178241490100633620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 1116987274648551468) (lf 7674701301061115166742) (lf 188423)) (node (lf 15637880999) (lf 126455380754476) (lf 15637880999) (lf 15637880999)) (node (lf 99740291233317385855918090) (lf 8486529206778466173004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007221) (lf 1130531063375659082) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 981896874993221643) (lf 1044926379994955814) (lf 5435957261)) (node (lf 11879702695) (lf 9150611980239078457396) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 15435907174) (lf 5704933443) (lf 5704933443)) (node (lf 3227913) (lf 747672309632122888) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 810733701947621404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 1116992771199942710) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255887) (lf 138001058529300) (lf 15101255887) (lf 15101255887)) (node (lf 3424567) (lf 936825693675978764) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 9150566931048665137180) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151800) (lf 8043735284817523802176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1071984270166999206) (lf 1130534359360454692) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3195245) (lf 6494001592850987663380) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 855765297758978068) (lf 548875)) (node (lf 55528894275619) (lf 8043591158634331406380) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 9150593972437638709312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 1103509463463952426) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 100064618414134) (lf 792723697592205344) (lf 1155085)) (node (lf 58827831877675) (lf 954862082686664756) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 126458065109076) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161192) (lf 7010429355525432049672) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5570224147) (lf 119853881704459) (lf 882809992917844030) (lf 5570224147)) (node (lf 106114751766673) (lf 100064014319670) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 1130500272620437512) (lf 14832804037) (lf 14832804037)) (node (lf 3408153) (lf 882780298453483528) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 981870486714007580) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 136347495497786) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821457) (lf 134700241305622) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 1044936278015803404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 855766396733489174) (lf 1597579)) (node (lf 12148056197) (lf 11543199788) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 13690830920) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407076245678) (lf 138001864130628) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 7114014727) (lf 936853181466918944) (lf 7527046286980976582794)) (node (lf 3020251173) (lf 1026919677798449204) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 8412724223781565628506) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 675614715594063880) (lf 2007261) (lf 2007261))) (node (node (lf 5704491029) (lf 15436177510) (lf 1071971072872398928) (lf 5704491029)) (node (lf 1482805) (lf 8412634131997808754742) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 1130484879725854732) (lf 16711950551) (lf 16711950551)) (node (lf 3326241) (lf 828743704692031500) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956079) (lf 1026940568519524410) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134550210374361710628) (lf 1130517866014703642) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 7010438369321756573716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 85770967695388) (lf 828759098526138390) (lf 10000343173)) (node (lf 12282355879) (lf 8412670155297269645356) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 16643981384) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 1103496271069052996) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 105562176995392) (lf 936849888569327652) (lf 1695883)) (node (lf 1433647) (lf 954862085505450036) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 125359358771296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3252619) (lf 882780298318970888) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248516) (lf 7822194192156302082076) (lf 8560226109981379395658) (lf 954862087519248516)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 1130534357749841932) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 693631310576697356) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 868410) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 792714901499150356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 954862086109429812) (lf 936831191234428950) (lf 1237127)) (node (lf 15637815461) (lf 136350985551916) (lf 15637815461) (lf 15637815461)) (node (lf 120410282221763) (lf 1035940072937799756) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 1130534362313244752) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 13690830859) (lf 828759099868315690) (lf 3288604689)) (node (lf 12819226795) (lf 98964503085108) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 828755799051681800) (lf 3244301) (lf 3244301))) (node (node (lf 1543675913) (lf 819740897981153308) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 1116992771602710582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159933796558) (lf 137998641971220) (lf 123159933796558) (lf 123159933796558)) (node (lf 3440955) (lf 6494001588452941152268) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841)) (node (lf 3359091) (lf 8781397857995132813332) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 819749694074175532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 9150611986836148224064) (lf 125908377182403) (lf 125908377182403)) (node (lf 827437) (lf 138001058758704) (lf 827437) (lf 827437))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 936839987327189024) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 1116991671687921716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 119861129461846) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 7674512142180183867400) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 1071961177267748926) (lf 14161191059)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1103489669972656136) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 936823494653034504) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615114) (lf 10469457948) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414162721943142426) (lf 112157300195386) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 1130531059885998102) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 909804095509413900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 954848891969896476) (lf 6493992586751244533782) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8412580083304722071596) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 117654858416200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 134704134553680) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 136347495383047) (lf 1071964470836232224) (lf 647185)) (node (lf 97318390292645) (lf 8412634130898297126964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1026940568922259546) (lf 16040730831) (lf 16040730831)) (node (lf 210015244697710) (lf 693629111553441800) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99516339626131) (lf 1138794) (lf 936853181466984510) (lf 99516339626131)) (node (lf 169328347742228) (lf 918834387998048310) (lf 169328347742228) (lf 169328347742228)) (node (lf 16644751572) (lf 1130493675819008012) (lf 16644751572) (lf 16644751572)) (node (lf 3260709) (lf 7453151215494289850380) (lf 3260709) (lf 3260709))) (node (node (lf 121506572181645) (lf 85769021095964) (lf 121506572181645) (lf 121506572181645)) (node (lf 96111964126363120197550110) (lf 1117012562409111610) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474179749) (lf 137999849668640) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359063) (lf 8559964871516177481748) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 8781442895090918227990) (lf 11074117765)) (node (lf 11879637157) (lf 963864886713696300) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 116561923440716) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056371) (lf 138002265882694) (lf 2056371) (lf 2056371))) (node (node (lf 1433759) (lf 119852807815179) (lf 855785095410728998) (lf 1433759)) (node (lf 7449485359) (lf 9150566944242804670516) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 136354475212896) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326211) (lf 1044909887320227848) (lf 3326211) (lf 3326211))) (node (node (lf 3691241495) (lf 6715425576528734748700) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 1008906380545622070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 1103472078591655956) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 7010456379322219577356) (lf 3309873) (lf 3309873))) (node (node (lf 1302683) (lf 8412679153700431380508) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 136347898544186) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214755541699262988326) (lf 1130507971080994852) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 909808493555613716) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 981883680853491723) (lf 765696601867157530) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 819754093060210740) (lf 12416589961) (lf 12416589961)) (node (lf 981897982156300426) (lf 13691240524) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523800631) (lf 5534653800828964536328) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 1071957877793341482) (lf 11879456909)) (node (lf 16040583343) (lf 864791188308705334) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1130480481410842632) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383))) (node (node (lf 153933775552520) (lf 7822239228152575868956) (lf 153933775552520) (lf 153933775552520)) (node (lf 106115288719541) (lf 981890277923356730) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665295518) (lf 1130531059751780372) (lf 123159665295518) (lf 123159665295518)) (node (lf 3244351) (lf 8781397853597086302220) (lf 3244351) (lf 3244351))) (node (node (lf 3422871587) (lf 125354795368476) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 963875880487796800) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 1103496269055787046) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 828759098391920660) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 1105931) (lf 8560226080294565445652) (lf 1335429)) (node (lf 11611185315) (lf 8412535047308448284716) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 1035933475868033088) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552868493) (lf 1116992772475125814) (lf 936845484885409824) (lf 112711552868493)) (node (lf 95669055742090) (lf 8043645206227906461748) (lf 95669055742090) (lf 95669055742090)) (node (lf 990906280989769868) (lf 125358687682646) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9445854497302812360888) (lf 675614713043927048) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 1117015860944044043) (lf 1044942878038360132) (lf 12013756563)) (node (lf 3959873587) (lf 864791191127326774) (lf 3959873587) (lf 3959873587)) (node (lf 1540295949585891350) (lf 1103492968507588616) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 7527136358968959959068) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1008922871206674490) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 8560199054298754662412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 963856091493089308) (lf 8781388851895389683734) (lf 4630585349)) (node (lf 1368103) (lf 963864884029227052) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 123152416637000) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 105562444988480) (lf 1044946171204288544) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 7896161325630509187124) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 126458467762266) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 7231817306008113594376) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670533) (lf 16643981323) (lf 1044942872669372484) (lf 117108525670533)) (node (lf 101716973625493) (lf 954863185017077814) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619183690) (lf 134702523580428) (lf 190221619183690) (lf 190221619183690)) (node (lf 3227943) (lf 5682272791614206427148) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873420) (lf 8412634117704157593628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 123153758814266) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 16845832224) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 6493947549655459119124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 94567328989228) (lf 909828289865531414) (lf 13221798021)) (node (lf 12416589991) (lf 123156845821996) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 119860458373196) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 138004279394374) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 1105992) (lf 936849888703545382) (lf 1187857)) (node (lf 4228243495) (lf 1008905281033994292) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 125352782151780) (lf 123159329734800) (lf 123159329734800)) (node (lf 3547567) (lf 7674584199774221926408) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 8043591149838238384156) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 1035927976967716918) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832738461) (lf 1130496974890811412) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 101164465258508) (lf 3424565) (lf 3424565))) (node (node (lf 2214846493) (lf 8265123215508996046876) (lf 2214846493) (lf 2214846493)) (node (lf 106115557171377) (lf 1116998268757803072) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 1103496268921569316) (lf 131407143526567) (lf 131407143526567)) (node (lf 3228009) (lf 828752501322055700) (lf 3228009) (lf 3228009)))) (node (node (node (lf 106507) (lf 1026919680415924276) (lf 84667093221402) (lf 106507)) (node (lf 828759099600830600) (lf 8043600170231632674868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 5534689829625983565832) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 981902372551442443) (lf 101166881488944) (lf 14027202705)) (node (lf 1369129474381430828) (lf 963870381587251254) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 882806691161735176) (lf 3293455) (lf 3293455))) (node (node (lf 50029725442067) (lf 8486322014807327686684) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184567) (lf 105560230330426) (lf 136902151184567) (lf 136902151184567)) (node (lf 23623114784) (lf 1130493676490096662) (lf 23623114784) (lf 23623114784)) (node (lf 3375425) (lf 792710504929165324) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 126454307012636) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8412697187890150195264) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 1130534359494672422) (lf 16712016103) (lf 16712016103)) (node (lf 3449251) (lf 8781442893991406600212) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 936849887495585812) (lf 548869)) (node (lf 8338730055520019054755) (lf 810742495758942252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 8486511185782886891584) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181262891) (lf 138000118366250) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269899) (lf 98965107228724) (lf 828759098794573850) (lf 1269899)) (node (lf 1044936280432214152) (lf 100067638165556) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436448781) (lf 1026937270387376212) (lf 5436448781) (lf 5436448781)) (node (lf 16577650871) (lf 6272559592575707807752) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 117656804900950) (lf 1044931877553094704) (lf 5570207763)) (node (lf 12953460911) (lf 100062672142390) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 1130494775062216712) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227927) (lf 7231979435594699227144) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 85766739279900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 123151745351738) (lf 16711688377) (lf 16711688377)) (node (lf 1843409) (lf 138001058545686) (lf 1843409) (lf 1843409)) (node (lf 3547567) (lf 101164465569804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 810733698323546123) (lf 765694402843901974) (lf 1597575)) (node (lf 12148121765) (lf 981879282807029804) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 12885934144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 134702926594110) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 119855827861562) (lf 114361557975072) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 105565196386356) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 136353804124246) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 828744803935240200) (lf 2105589) (lf 2105589))) (node (node (lf 29139004465171) (lf 1117018061242564708) (lf 936859785516154954) (lf 29139004465171)) (node (lf 12282388643) (lf 100062672257078) (lf 12282388643) (lf 12282388643)) (node (lf 1761431) (lf 1130531058946473992) (lf 1761431) (lf 1761431)) (node (lf 3211553) (lf 6124985642184786214924) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 8486367050803601473564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 14362001466) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258149) (lf 1130511268944838682) (lf 7047258149) (lf 7047258149)) (node (lf 3244369) (lf 6272568606372032331796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 10469212167) (lf 8560036930209727168534) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 918828889097732140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 15435874376) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 12885426187) (lf 828759099465662500) (lf 1695889)) (node (lf 846773498580123788) (lf 954862084163272756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553310987325458780586000) (lf 1117012562812010586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 792708304429383688) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 774704901707366428) (lf 1044946171204288582) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 8265123229802647207990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698504347) (lf 1103496267310956556) (lf 14698504347) (lf 14698504347)) (node (lf 3195179) (lf 7674521151578461880332) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 126450951569466) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273252903) (lf 138002668584992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 7674539170375017906196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 319495) (lf 98965106671668) (lf 8560145016600784257046) (lf 319495)) (node (lf 15637733513) (lf 11543593004) (lf 15637733513) (lf 15637733513)) (node (lf 99740291233317385788735498) (lf 1026932872340865100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1130534361910591562) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1026932874287022156) (lf 1071947978161831974) (lf 2214731785)) (node (lf 12819243183) (lf 1026919679543509044) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 136354877866086) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7453232278088559411208) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851398) (lf 98966515908636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 100064014712886) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101255839) (lf 1130507970007253012) (lf 15101255839) (lf 15101255839)) (node (lf 3522871) (lf 828752500785184780) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 8412724189696705167388) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151792) (lf 8265096213702441074752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108013067185963174) (lf 1130496976098770982) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244399) (lf 828753600833699860) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 7674701299961603538964) (lf 286739)) (node (lf 29140078338053) (lf 8486313016404165951532) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904068) (lf 1008911878103760960) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 876621) (lf 1130531061228175402) (lf 876621) (lf 876621))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 101166075904032) (lf 42334217805837)) (node (lf 58827831894059) (lf 981883680853540916) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 14227947604) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924214) (lf 7231790284410349322248) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 119856096428122) (lf 104465953243198) (lf 10134659219)) (node (lf 12953460881) (lf 864791188845625398) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 134702523547656) (lf 14832803989) (lf 14832803989)) (node (lf 3424537) (lf 7674728314962298044424) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 1008892084880883740) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 8456306746) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 137998776188950) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1071957875780075532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 864776894657298439) (lf 82468069965846) (lf 1335443)) (node (lf 15369412773) (lf 94566456180780) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 1117004865827602504) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040706222) (lf 16443179078) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046286980775231620) (lf 9329000506) (lf 107756837699616) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 98963160629300) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 123159932829786) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 7453160220494521352200) (lf 2007229) (lf 2007229))) (node (node (lf 5704687637) (lf 1117019160754192486) (lf 1071984267011932264) (lf 5704687637)) (node (lf 29140480991253) (lf 8486421108292781178934) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950549) (lf 1130485979237498892) (lf 16711950549) (lf 16711950549)) (node (lf 3178789) (lf 7010429357724455305228) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 864776898818342940) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956063) (lf 1035947767908483130) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108474425541) (lf 1130531060154433562) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424597) (lf 675621312663830548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 792716002487304214) (lf 11074084997)) (node (lf 15503581351) (lf 954857686116761644) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 1032264) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 1130517868833275972) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 112159246352456) (lf 7674701308757696561188) (lf 1302663)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 9150612004428334268512) (lf 123709085573325) (lf 123709085573325)) (node (lf 3285391) (lf 74771488571400) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 8781695128555888640080) (lf 1237015)) (node (lf 65425170161687) (lf 981884782781349942) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853197) (lf 1130485979774369812) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 6272586616372495335436) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 116558702215196) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8456585274) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 1130496975964553252) (lf 65427854647335) (lf 65427854647335)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 954862082686615563) (lf 1044917583901933590) (lf 1368199)) (node (lf 12416491657) (lf 11543756844) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300482) (lf 13691076684) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147447) (lf 1103512766159634536) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 963886874261880843) (lf 101166478835754) (lf 5436088337)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1032298) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685))) (node (node (lf 2214780937) (lf 7084369465202851627036) (lf 2214780937) (lf 2214780937)) (node (lf 9076626847213796245654) (lf 105557948629050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008926177661403294) (lf 1130514567077117972) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3473723) (lf 828753600296828940) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 1008892086894460956) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 954868682575216704) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1130511269750145062) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391859) (lf 828755799856988180) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 85770966892555) (lf 936830091722801172) (lf 1106053)) (node (lf 10773348923200854310916) (lf 7084369473998944649260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1026926276613275712) (lf 125908377247941) (lf 125908377247941)) (node (lf 630829) (lf 1130507971886301232) (lf 630829) (lf 630829))) (node (node (lf 81000834017453136398098442) (lf 12214919222) (lf 101166881308704) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 98964502691892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249018089) (lf 8559955857719852957704) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403111059) (lf 15033491552) (lf 107764488126532) (lf 10403111059)) (node (lf 3959857203) (lf 8265006136212335362102) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 1130511267736879112) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 1044909887320539144) (lf 3244315) (lf 3244315))) (node (node (lf 981870491076804746) (lf 1116978477548388380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11584834533905444192282) (lf 13690830906) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 936825693676290060) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 954848888546885643) (lf 828752501456273430) (lf 1089541)) (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 14362001480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974931) (lf 138002669437008) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 136347495383051) (lf 114354578571296) (lf 647179)) (node (lf 97318390292621) (lf 918833287144243252) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 125358956118106) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640382) (lf 6125012661583527231496) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525670547) (lf 136348770959466) (lf 1044939574134489150) (lf 117108525670547)) (node (lf 101716973740181) (lf 8043735279319965663286) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644833494) (lf 1130494775330652172) (lf 16644833494) (lf 16644833494)) (node (lf 3309861) (lf 7674512144379207122956) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 10469572636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96114251527134608856825886) (lf 119855223881786) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1099005867797004484) (lf 138000118136864) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424599) (lf 8781325800401094754324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 963864887317676076) (lf 855785094336987158) (lf 13221601413)) (node (lf 12416508069) (lf 119858310889516) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 8412679180088710447180) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 134704133701702) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 123154362794056) (lf 882806693175001126) (lf 1695903)) (node (lf 3154468903) (lf 981883683269722164) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 15033417824) (lf 114912791199888) (lf 114912791199888)) (node (lf 3350935) (lf 1071931485487104008) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 810733698726395932) (lf 5838921751) (lf 5838921751)) (node (lf 11437512784544503578646) (lf 1026920777712959542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 3326257) (lf 693631313126834188) (lf 3326257) (lf 3326257))) (node (node (lf 12819095703) (lf 8486466129995403804700) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 981890277923422272) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777123) (lf 1130511269615927332) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408231) (lf 936830091722489876) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9731907717) (lf 981883684142137396) (lf 792718200034033690) (lf 9731907717)) (node (lf 15637881009) (lf 7527091336166825705524) (lf 15637881009) (lf 15637881009)) (node (lf 981896882577490058) (lf 117661971955796) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798679) (lf 5682227753418909384712) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 14228185172) (lf 1044928579018211370) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 100060390441014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1103463281693196296) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 792708305905909768) (lf 3211535) (lf 3211535))) (node (node (lf 153933775536136) (lf 8043600157037493141532) (lf 153933775536136) (lf 153933775536136)) (node (lf 12416639157) (lf 1008911876090232890) (lf 12416639157) (lf 12416639157)) (node (lf 119861130412190) (lf 1130534358286712852) (lf 119861130412190) (lf 119861130412190)) (node (lf 3277119) (lf 828755799320117260) (lf 3277119) (lf 3277119))) (node (node (lf 6644097059) (lf 9150611967044938924060) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 117660629778496) (lf 6644359235) (lf 6644359235)) (node (lf 1621353597059760200) (lf 1130517866820010022) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375481) (lf 792714902975676436) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 8781587009179482718228) (lf 1597573)) (node (lf 12148056227) (lf 819749697295401004) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 12885770304) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076833871) (lf 1103496269726875696) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293049477) (lf 100064618856502) (lf 1044931877552914464) (lf 95118293049477)) (node (lf 94569476931722) (lf 8265006135112823734324) (lf 94569476931722) (lf 94569476931722)) (node (lf 990904631520952460) (lf 1026938371241181270) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056411) (lf 6051207670890045292552) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 15301927012) (lf 1071964475802632260) (lf 14161240211)) (node (lf 3959840803) (lf 105565330604086) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 1130514566271811592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3440925) (lf 5534689831825006821388) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 7822284264148849655836) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 14227767354) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8781559983183671934988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 6494001593950499291158) (lf 1409392645)) (node (lf 56628540203047) (lf 11543314476) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 15033172040) (lf 57729259987013) (lf 57729259987013)) (node (lf 1666396739890462770) (lf 138001460543550) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 954868679756480523) (lf 1044949469739221024) (lf 1187979)) (node (lf 97318390243469) (lf 8043735278220454035508) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 1035947769519194202) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248821441) (lf 693629114103578632) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136348821) (lf 16644137080) (lf 1071964470836248644) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 8486466144289054965814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 190221619183642) (lf 1130507969470382092) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260711) (lf 6124994649384040972300) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 8486421093999130017820) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565935550638) (lf 1035953265466703930) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099005867796758692) (lf 138001460477984) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440987) (lf 828747003763834900) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 936849887629803542) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 8486529189186280128556) (lf 11879637129) (lf 11879637129)) (node (lf 58829979607107) (lf 8412724216084984234060) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 138004682096710) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 1138760) (lf 1044936279760633894) (lf 1140957193)) (node (lf 7449468967) (lf 8486529193584326639668) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 6272640657369000624136) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 8264952078723155656732) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101288663) (lf 1103478675661520916) (lf 15101288663) (lf 15101288663)) (node (lf 3506485) (lf 855760899175350284) (lf 3506485) (lf 3506485))) (node (node (lf 53328528793629) (lf 8412697168098940895260) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695665) (lf 105561572573248) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 1130517866685792292) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 738671707447132180) (lf 3309929) (lf 3309929)))) (node (node (node (lf 221195) (lf 1035926879402246196) (lf 909811792090497050) (lf 221195)) (node (lf 1044936280432230564) (lf 8264961099116549947444) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436448843) (lf 981901275455766612) (lf 5436448843) (lf 5436448843)) (node (lf 16712130775) (lf 5682263782215928414216) (lf 16712130775) (lf 16712130775))) (node (node (lf 936845489248239752) (lf 1008923970718318603) (lf 936849889374634032) (lf 936845489248239752)) (node (lf 1369121227842879504) (lf 981884780365168694) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647172) (lf 137997836353544) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326223) (lf 101164197134344) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 819740901202378780) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 12885426234) (lf 16711622839) (lf 16711622839)) (node (lf 193520556703776) (lf 1130494776001740822) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408193) (lf 7674638245168773726220) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 10469851164) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1130500274902138922) (lf 16712016101) (lf 16712016101)) (node (lf 3473785) (lf 855785094202769428) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p35870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306a928c707249f1fd437c524d85aa48ec90447558da61d52925c007086d491e03f80811b3d48ee07880e91a45484617886a50d42076c91d4703900a1c0a906c0850336067405380531aad1c663f48718a3e71a9435080c323e5375e6eb8d03088237621e0c6a507824844042920d061a0bc492382c3249308041505247861a38f4921c3d724270d741df430da4260c3290ad18505f50c369068de51bfa07bc0339211010a0c341e092431c4a0b9c15b8e1101020b5c90a81db078e0f0c1a483d704821cf43fa91fd0df2036c25180bca42b0f049218e251b96039c694924503ae491c90a83bea48f1954324827506dd491617383090785490e9068de51bfa07bc908808507820a8c35282f905860bb4150802f244e36c403f9243248203b46e5524385da484404282a1004a0c3425181db01b549061688067017a482437c83c90d9a0efc39e8349048148360ed920ca47f483c1e48349077d48ee1e383c306ba0faa912c2f106dd48366e5920d247e34a2906d23b01a248940b7920ca47f09bc71e523d900a1ce291dd21107820afc410c6a50d420f1c41083c2a473201c38a521187821d4c1739211246f076c1e15211878248543a9c6a5058e0b2c04482ed24210c361e086a5017e030c06283c3061a1d4c1639235859648460fd82a08ea70f0406180c507860c3471283c923f6031c05f82a30d4a1a8434f809d01ee03cc23a8e6d1b960fac6948e6724220d7403180831bfa0b443a9458b88f61a7c248848f1cbe394c7368069094e0fbc21e84b70ae615dc2bc85150b1548ce402878ca463201c37b43c1878238f28fac6a50d4247d2902c0bd240a1c92917c69f245b021c0ca5201a402067c0428d4ca4571a9435083bf24470f1c17383eaa3fb1954324806d00de0dbc8fe43c1878201ac0688d292456372a1e0cdcb078238941eb83bf06be365c13a816f1a510f063678e1107820a946f292231b9609bc694922b83b60f1c1af922982de365a913c1d323d5488e1e086cf1c2203541738e25054a37949118dcb244a09bc694522582e205bc6bb8d97021e0582911c6cf1c220f041738e25054a37941af8d9704de34a40b78dcaa4431c243f4873e87831b3c1e08e10a42b0f5c71e51ef878e20861bd83ea8d9f022490a43c187820f248f781db24261b3c04083c900da0f1c1a483631bfa019c0f982d704821ce439e86c50d9a1d3437c88211c4a488417d4821a4260c3c6e5882101b6128c25980bd01de39b2410cdcb0d4a1a8c04280871a9a06f46d8819f1041488606e806d1c4a038c0748d4d1a5248760258078a437123c23a43c1878247be0ed92130d3e365c90e83c301b20bb42bb8e110a2a486c080810923dd48760ed921307924874367c0c50196036416682e70d9e389290ec1db2439487e045917ea43b0f1c1bd8e3ca43701941df83c306920b3417881591bfa1c2c0f9824124331b4c3a047e190121f8290bc741017a1b4c37e43c187820efa905c69f24154856176829ca427372c908c1c30d3e07140e38db11b2e021c905520f83e60902906c3c11b2d482e08b81988d9f1b3c6e5520985f6481e05e874d240b201437a475381e20bec3a686c50dea02f42538e5e8d9f1a7c07682fb0ea61b3c39585730af207ac0cd9201032a36c2901c1db078d48060cd819d033e35dc6a691ff80a6029a8fec0cf01a20f1a8fdc0c323f303141e351f78a2205228fac0c501f247ce1f583c2a3e3458434551efa3d636c28f6c22f231547ae34f9163810e06623b3c66922c50f061af8e3c877f0f0406a83be8dbb1b743b351b7a36e1da28f4c5010db71ec434786db1001479e36f91bea3cb19a48ed86df8dbe202a8f1c1e50af9478604d84a0a3bf05fc0d351dd8f620c5c36d875f0665476e33486b8a35746ac3b451d98ff21d6e404875aa3a719948e946df8dbe1fdc34751d789c214028eac6770862146a8e9c321068147460ed83c301b215d28e7c1230665473631e8332a39719a434751c983fe00d28e3c1e70af947160f4857ca3871b7c3be51c18f5e14028dfc6750d7146f60f483cea3771df43b1c80d0ec51d762bd87ad10121f2236cc75d079e1b643c051b9901646de4068758a36b0c5419951b38a9e1aca8d8c15706ad1fc63f8863ea35f1c7c3d7c7fd0f5d1c4636d8710a35b1eac3ddc80d0f7546ae40687f6a3531b643b28356a34f146c8d2c7ab0f6b20343da51a3a33a19728d0c71f233f1ff43ae519d805e00c42d0519b873a1aca8ccc2eb0535465e2ac8417093146562bd84dd8ff61ff43e544d389a6031c26e45b78cc216da8c9c4e109fd464600d80310841463e176829aa31b0ce40898142a31719941c08399067d46260878142a30f0bfc8c2c739230720143a6518187361aca0ffc1fd03fe19728bfc4b708f145f633f856ca2f7155424e517980d601e28bbc10f028945d62aa84a0a2e712cc26d458b886a131c3c688050f4516162c585850d6545c625984db018615ca8b6c665045e16fa2b8c08b07f245b22b6c57101ae15b28b7c06b01f601e28b6c48d096211c28b5c239044a00d28b4c55d07461aca8b3c55d0d651f5640487d4a2cb155435951638d1a1adc8b0c7f722bf2034405515d8cda1a3a8adc11f03254566337868ea2af13bc2788034a2ab4554308822f15d54556115822f1425454e18e83a7071d454610082eb04a5) (ReplayFast.packedGroup 6 0x47cc16a8a5905fe1d3436292b9198129661528dcd04e237aa17ec3c12422075c93491870f324ad4959924705f9187e1388e3285fb0f042e681f300ce47cc16a8e55256e0bf41e085cd23e61a7c30f861d257e482c3a98d4314b228bc07192bca57f47cc34f8e59198a2f4c07892bd8302490295bc3c10b9a171472e91f305aa0a941538dd91a8609cc9058e59247612a495b861d051a2f4a95bc1f300ce1a7c6608bcd256e060436280bd0e9a1be418086cd07921cf41df92bb8692483a3ccc1d724d2461c90883c10f324ad66ce85cd1b511e661e092b30c1212b40eb9269248e461c8f982d524224ad49408df10b860fcc6fd82a925760bfc3a686c50f324ae423352bb81da36d295cc6f50e8a0a4c14a81f10302373405e827301d2341a95ac3c12566075c934924723e60aa495a52b78dea1d1405e8181052d4ad60f980670c120b5417ec2930e8a1d1c36286c90e9a1cec9078349077e0f2417e52b3a30e0f049088de72563173470352af81ee015405352a3a53e4a8a15cc08905da0a7415c875300da4ab602592a6a533020403381f324ea49fe149873b24e3201c3a3524fa49e1cf2937c06724e9461e8f992710552461a932d26f19c9461e93292710102484494086490ca217ac0eb9269078247cc16a91871b3a07cc93a87390e761b14364874d0e8e0a4c3048dab241636b40789284a30f49c494c92650102484494086490ca217ac1e091f3230e4ab4957808503ae49a416a869f2542339465e8bc919d2026494f80a50c4648ec23a80d924fd4abe040869f1cc6492c6f980f103e6490465e81811791461e938926524224a0432486510bd6075c93483c123e60b5407b920b255a4a8494f9186a55b182467251879be6347c93a80e9230d4a6690886490ca217ac93183c0a4cb49c490892810c9219442f581d724d20f048f982d50ea64a6493280811a6e34c4699927501da071490b5299895e49946a15271a4224a0432486510bd6075c93483c123e60b5434f92710572379c7038d09095e03a494c8d3900724a6c22284411c1638142b88e091a72367c92386a50d461a7c0de8db7033e4aac4fd845713c14aae0e2819f017a024c954c6f5100a1ba294cd2a924e2484415c8d091c0e021494c84450882382c70280f7092a015c05552a9a4e2484415c8d091c0e075c93486a50d461d4c161822b010a4a6402a84450882382c70280f7092a10a4054851103750ae604482ed053a0ae43a9527180da49c404482ed053a0a843a9801d254f03cc03c5271a422192432885eb03ae49a46cf927101f64a7c95052a581c60abc17f52a3810a012c05352a18d3e32f45e4817f13f94a7e0368079253b1a94351804b009a06fa938c3c11c0e12bc0eb9269248e484494086490ca217ac03691f305aa1a7c70580f1197a2f24623927f087a03149388e04a53700e4369807504861b8400986c50f1a10da905c4b12415492e25684af1ca91b5e3ca80bd0dae1bfa369c7390e821b1436986e10f26492a94cd2110572021494086490ca217ac0eb9269078247cc16a8de71c0e342425780e9252203dc94c80d9241638241f984370f1a1e4c36286d30dc21d0403a800504854a660eb806d252f12cc06d52958d9a4a4e37c80bc857302140eb82ed053a0f1c15c835f04f94a4691d82d50d3e491c6cf8e071a1212bc65e8bc903024a3e05e86f50df21b1436686e10f22492e9258074a51b1fd43c8528b85da380293fc1d724d20f0c1e383c906920c043a686c50dea1ce405e824524fd4a2615c829ca50f1d043e28792a50b33945e4828d05fd4a0e6728bc9017a0a3437e875505fd4a0603380691be149f604082d50d3e49f42548ce5197a2f2414682ff0e9a1b1437a8739017a49d493fc1811b3949f634f8df71cb249d425787410da61e4c21b843907e61454731927b896e15da93cc24324ef07b4150527583e6090a939ce1b243717341f9843aa417021434f921aa3e7482c8f98d0d24cf039c6dc51f3a4220f0493381db23e638546f48dff03e649ac16f80670d4a1944324827b04de178c71182c30b8a090c39e86cd0fce2994313926f851a2f22930c6a50d421954324836f07d60efa905d267010a0f0493592111bd20b7c033920b01aa070c0eb81d31b4201fc05e86f90d9a1cf470a92611c46171412181ed03e60a846ff520ba4ce02149088de9078249bc8f98dff03e60b7c033927324d60b7c033873d0d9a1be490580bca3e70214176829d05720f0c1e382a106f6007401291f300f209f2937c07f010236846ff91eb05da49b601782a0a4c309ec9305267878249ac9088de905be019c3a98d3b0d9e01f46ff926724da49d493780bd078e032c905cdb9038a071c6d0920b1b0549d60f982df00ce1be4366873d24e7090c2e68e1aa4db49b469d527180a201e2933d2111bd21d4c3678dff03e634ec1e0926b05be019c1a482410e7a1b3437c926724df01f40e1926ea4cf37a43a986cf1bfe07cc16f80670692090439e86cd0df234ec03e926b24ce49be05e926d81c236e2935c4af1c35499e93392691b4207146dc5269810e482a933cd83038e36e2932c2a724c72994533861d14dd49866dc8d0d02de360a926d24d0952348a92fc6091c65497604882fb24b71bac92cc8070e9d495e04584b101b549565848a21051a2d8a383c7f50e0d494e6138c1f0c3a)) (q (ReplayFast.packedGroup 6 0x1a848f982f523dd4b0e0e992690caa192417c82b905ea375c1e392c306dd4b8618e83b107214b7e0b792dd82da354a96dc4b50c5d202e406880b23b54b666cf86091b5547d606191f4a5af042436452d585f20ae4969c2f525914b4625a80daa59f0b3c1688de6a597170431552c9897618ba961c2510c55489e0889226a3ff030c06491fe9aa34b0c6a88d2d033a34c26a8c1a3033e3542961cd531b3206846994d579aae05ac6be52b781ae18ba959cdc5038e3642958d2cb1af207146bd528b838636dc0e281c71b3e49a46c052858526461e05e92310e8d373e6e791871a714a0e0b78d8ea4830224176829d05420a8c0f69240a4c707cc2e68246a4c3019c90792b1048949463fa873ca47f36046ae816d1a11373e15782a71b9d1b963fa86e48ea718246f946c980ca02f49288158857348441e086510c9247cc15c87530d9237cc6bf92b70bd637c493092851bce36d404084af00ca0b540e392b31bf6170c941523b817a378e37a86c58d8a1d3418046c98572484436492608d9b03c405e46c98d921d4c15c83c123e6484432886490d9a09c413785e31bc648fc6c84de384de09c4104806705aa1a7c1d2923b1cba378c931822719d224ac65e8bc915d2188c903831703020cc48db8390a4cb20343b44de39cba4a146f14e5d8b8a173472e4de3a4ca34246e4cd8102de36da366c75323e648441e086a50ca2192436685e31b92376c6f192850b8a0b0c6e7926524c5372632886430b720a043528dc9250a0b0c0459263054a0abc7038d391c1e1734079804b19b202ac2d484911c094a16045869f05da0a84019847901ae375e1e1837b078d37260f7806705aa1e646e482430e721b143a682ff01da37126e4c2a3054a1b3c70446cd84f61d4c1e091f305aa484432886490bd61b346ed8dd91a0648ec25785cd1b92377c2228c469b93340c6ec80670d3e482c2b88d351bae4a6a366c3c123e60ae43a986cd1b9248fe68f816f1b8937261e091f305721d4c3668dc90b9a48fa6e4d1f3247607bc90886490ca217ac03383c105aa090c6e4923f9a3605bc6e1523b81d2038c91d920b19e937261e084af0e721b143a691f31b920f048f982d505fe4a1415186cf1a11372639c86c50dd200ec3698445088205bc6e3808b0d3e482c25885711a8211d403e82af08f60252366c06705aa1a7c6c88d7d19f6363c0f780e9095e173412186d3088a11046c985711b151b2690891f305721d4c6e486cd0c9219541df836f078219442f5928b0d9248fa945d2110c9219441e091f30ea637241df865505720dbc36685eb0d924b049618e5c8d9b4a2c03283bf06920f0416a923705da379c70384af0b9a091439e86cd0fce189a945c69f1b22360404582ed05420f0c01980d708f137263a982b924221a7c6e4928b1b22360404592cea51737243a982b923e648441e0869f0ca21924964808b0bd64a2c6f392cf85da0a84019926108f20dec94ac0d7078d4a2e32a8649252a0dbc9459202a52b1a7c045806505aa0dec90180d905da11e47038db700620fb425785cd01da071c9138b5d02ae10ec3c8924725294b2670482ed24c20dec9014dc9a42237241e08deb0c9219442f58e31258717346724dc981020ae48f992110782194432486c90bc648fc96192c11b92071c07692cf095e397295cc69f011611d46a1848f1cb148fe6fd8df10b863392364c2b924221b246bf92b31b691b268f9827b14b209c404082b907820b5490886c9054a35f491f81c71bb212bc9674a5981da03a467f4753a3e648441e08a5925721d4c30492c901da03a46e4827b19fd4b261e087530c124b2495c8a59095a020c8f982d524224b3c0e386c9054a48fe6e482711b651b260f9806705261d143a386c50d921d3439d923f05f5372632886490bc64b046e452cf80ce0b5405e86f50df21b14366874d0e7a483c1a483bf07920c0290ed1d90d191d4e96492b914b2019c1e084ad010647cc16a87530d9e48746db81c7017a1be4366873d02de342413d826f1c1e373c2e281ef04854b3628a8576a43b1b3c06e80e901c6342469c806b24394b1616a9206a5434b143754753a5924ae452c8067078212b404191f305aa1a941518753058609bc68480e9240e071c6db47538ea6021415192c9257229641e084ad010647cc908869f0ca2192417682a1005e07b491392cb248203b40748d9919fe09ec2f18dc90b8a32f49508ce508ae029463552cb838e072c6cc52c9a57229641e084ad01060ae48f992112592360404482ed053a0a84151802f03da35ec91380ed1af2071492052c981060b5430481f3258609ec1388cfb1afa03a41528293258f1d1c962d25905fd4b0e32886490bc63654960c5c519c94ae690882b924c1461e1528d3494b348446f592111b6a0f0490891f3057229646f38d7f00ca12b404182d501da071c90382a51b9a09bc8c352b384f6461e0b78d0694b335fc03284ad01060b5404482ed053a0a84151802f244e36740e58db505fb03b490342b9a4220ae417e47999be6173472a42fda30e075c93483c123e60b54908924725661e6495a82fd1be64a046f884af256e296430e92b8a57f496c04a52bd900e1baa95cc69f198a2f4c1468181240f481c17f4a59a42247cc95b83c11be2170c52c8dfaa56f03c40718df7241634da52cc3c124221a7c6f884af2502) (q (ReplayFast.packedGroup 6 0x4a663e286d0a4ff006c02581c1032d481690281eaa4931fa437d51e989c647a28e1c4dd0af9308e334868c8f7b20243de47fb8ffa1fea3d6c6fd01791df66d292691b111da69348da28c4b1ee43e788128b4f20243d6431f82d60cca17ec3170665065618f85a70efa18940ea92690ed236246df81c700ca385c61186a50d461a7c0cc8195005e00c408881c12492380c8e192c91c8e0bf425184ad08f2390217ec2cf01020bf28e1ce171c060b3c611869f01b211e472091c305e637b46eb9298a387385c70182cf010203b48e18e46a49349a46c481c701da019434f838b0542029406c82cd05de11d47238e410106470e2569206918709ec7224769a4d21a9435088c30ed2308c35286550c920dcc1b6824d2492095c1bd82c314d5230e61186a50caa19241e48a6b0c860dcc1b6824d2492470a312c77d1b4a189446186438792190c9748bcea3071d148c182fa91871a8435285a70efa3694312876987ce4bb2312c6250b4e36843be8da505a60c7c32a8649069209346ce836b00ce0dec3b482ef1b6236640e483cb01da230c90484af1b5129ae5158a6b075228da3b4c0671b3e491c0f9927f241d18963be85a7063e1da43128d9c8ed3369461186a50d4249243b492ef145629ac1d48a3706f60f8a977c6a525dd1da66d286a50ed24bbe16182571b454bb63218b7c8ed31da451546258b4e1df435286a1047a0f9c3124c238d4a022404282c710b918966cc877d1b3a019c2d38da11b4a0b4c18f81c9079603b45be88c318460bec90483b10ea2128c3fa873d048a18bc3128db08efb169c3be92d51b41470e12b82c296cf0f5c6d145a7863e4bbc18f85a723e648da2d3cbcd0b4e36948e183a919dd169e5e686550c9249a4976825d06e6169c32183090ed329ac1d88a1e8c87190c1d383b11845190e5b383a91639169e328864325da09a413b85b924d21954324825d06e6375472291c30ed2169c5ab4769979a0be418e87690721470e9778c1e8ed30f348e18768a5df0c2453352eda4d22f3432a864906da4bb41848a6b25de287a976c6550c920db45e692ed163a308c977c3b11c514bb632a864906da2f3471483a9074e2d9a974c3ab160d4b9612a836aa5874764198431f863e2f328f7d2751baf17043144a8583ae0dba3bed1f303a64b0c6eb8e14863f19543248a850ed220343ac831f23e61df4972926912720dbc12891ef0c560ae28f7c6430ca2095413085b923de2bb41088cdaa5cb1df46d152e38ce61ae23bec31f0d8b47cc0ed8dd6863f1b1418f8a850ed220343be92e31c2e4b941348dd5079a4bda972c31f1c514b8e362831f1b4a0a8c1c58e03150a1da44068759054a4b94576c31706611b1618f8aed0d894956714825704ba37541528e1695db0d2449c82a30716380c7148aed054a385c13a92e91a25308695c8e4096cb39042568e468717021c1c54aed9c52021c1518dd504de09a46898e1715da34fc1538e0303f60a7a576d2691b124b9c0b68d66927347cc3cec1d3078d1b161a4831f0546369436791f3078e367c0eb8d791b32368c977816f19f90c7e92a831e87170a7c14e802f01aa47aa18fc38b074a2a143b4880d0fee1d6415186a50caa1924350831f12720ea43ce86c5010e49a41b68b1d07c60c1c14e8e008d8b0a8c6cf86c501122a9249cc38b074a0a8c49c92f124d2367c3628aa583da0a7a3cec6430ca21e741bd837f06ee308c6108aa50cd21a3419885ed041216e4979479d8c8619445b38b1d25c60e1c1988b6504120844334868d16ae17b42dc431f87160e9432a8649063e1e72542c6550c924bb41d2838b072a0c7c18e879d862e1b1493492f107521e74542825725c60dcc58e4a85a4d21a9432a86490d420db41f28b1c8f3b1954324879d25c6462c1b68a848f3b1a943218655154a2c741bb833e8d8b0a8c34f8d9f01120a7c14e801d006607ec10080c501b20b3417182ef08f2366c6ce8da11b6236ac15780670482020c2568d310e8202ac3e2847b0dfa1e7423183f11b4e12546d680f1017a0ecc677438b85160e2c5768cef07524be46d192ef04ae09a467e8d9d1b42018c074920f0d8a1ce297ccd9b054a36846d192f78c86194413b85b925e62c745ab821125c54bce1bd8377154a08446084aed87160e9435286a107620e9c6118aed1b46337613483e695db190c32a86511b36462c1528aed1b42084466e85b904ee368a1c5c38b24ab0ec4677438ba4d20e2c1d286550c924bc41d492f30412495412b8373163a4b8c1c38b65066219a497a5255a4d20a8c32a864924a94bce93482a30caa1924979925586da4952979c65525e60ddc8c58b1ca5e749a497886a50c86194435092f3150a2c741c38b650cd24bdc1088b570b7209dc1f352f786624bd63b0878710061a3a979c6430caa1944324837306f609942dc861518214bc632186550ca219245b3836d06e6095c13285b90c2a3372976c39107260c7418b92e5a5ca4bb48f78cfd1b464bbe13a826f1b420a946cd52ed9b4a344c9348d8925da34fc9738d6702d636fa976c2ab054e37541358e16a5cb4b94975cda525d336fc934816f1b1149a60e89268a5cf021c34f8111035a065a972d1f323de48dc6d192e386f60e0454251efa3e6074c96191ef078547ce17a82e7057147be91386a50c8619548f783d706822baa8f7c1d30d4a) (ReplayFast.packedGroup 6 0x491c71181c300c64d1491480bd0dee201c3a38715018603240cd8d4f081a35446a0838d1b1606240078105052235a41518057014d35066db819d1ab910366a7819b081a07541db9309248e388c0e18063268a48a405e86f7100e1d1c38a82a9018603248ff838d262a06249a9800f1a820a4415180a7241a11146a451ff833610340ea83b72612491c71181c300c64d1491480bd0dea20143d180c30192382c6db8445033e34e402980a908f607942634d4f876e4c240ea9247268a48a471181c300c602f437b88070e8e05fc154931526a6066c0ec91ff1a9e4b746bd4d4f833a05bc6a751ff83aa0edc9849247267a05bc6998db723fe36ca99ecd811a5e35f48ffd1ff03e24cf29a9c19f1b6e36cc0f882ab052135061db9309268a48a471181d5248e070c02d80531b16350298ac255076d103698a9345081a4d3c0ea83b72612491c71181c300c648a405e86f7100e1d1c1c6935305220a8c9ac5353a68a07541db9309248e388c0e18063245202f437a88050dc20aa40029353088e01d29acd345081a4d3c1c683b705524d5e9069355888e4d4e12e82611c7548360ea83b72612491c71181c300c64d1491480bd0dee201c38a86f5100a1b8415480c304aa01d400180390076060c6d9920d1a69362e0318d8aa6a3018c01b8074a69f0edc98481d5265f065496c8db0a65318242335315876e4c24955d34f1b6d48a616c9328881b388c9a281d5076e4c2492381c301ae0324031869f08ea11e4246920b08f610347088e0505c2362e6bc80bc881b0fb400f8031081935e637a88050dc2018c3c4c03d088201d2206c1d5076e4c249238e230386018c16c80bd0dea20143c486e90d4a1a8c0de8d791b8234cc01e8441081a024c27e81451aa135e60ec82d91c4607541db9309248e018c0b78d8b1a5e35e401e92aa9c474d1425781d92452372a154c2a91c46076c70b4e238552035c06a8e2324d618bc7124987833e261a711c2a91c46386a231c2950c2e118a947c2d9071a0044009818908be0a5a711c1d5076e4c2492382a91bfe0b640e18063017a1be43fa879101ae032434f928f1c46111c997843707da0fcc98a532f81ae03542e085c3265d4a3e15483b704ca3852154c0d701aa18bc1545255888e3086031928e855330846e5806303aa0edc6109211261249dc60182a90c0a36da154d247032a36dc0e1838d05521d1c40386f7269602f2154c2a90529308635086a5076e48441f39309184249545bf8c1f051a4d3e0ec816f1b01495698483cb24aa380a610c3b72612035c06a862f242249dc35086a507ce07540e180630d464d3c1e58c211b4a02340cf81bd058e254a9a7d2472412309c5bf8c1f0c464c5c7234c2181ae0f2c723934f095212b42578c20a69f07541db9309248e070c0319206a497492c72f84ab1ccd4d360ec8d88a6831bd405e5333800a01d2992c3cb071a289293bd32d05a6380a90bc0d5019207b40f993409bc702f41e58de29b2b365416f82e11bd936566fe82dd1c8d1dd62e692748e13485c12143b78e1207646bf81db1b1235ec06b80d5076e4c946c383cb1b061dd40ea8d7900fe0b7407381c300c636543a087c50dfa02f425792829b2b0b7412185c504ee36521dbc70903b235fc3ba81db1b120b7406b80d500c60edc12185c10c66365c2e68d8e8eeb035406481ed03e60a846c043b780c61c240ec81db1b1207546bc8d7f1af6039c93b82dd0e7220143a683b706024c8a1dbc1d90e1235ec07381d51af201fc6bf81db1b120b740e180630e821f1437e80bd0e7a1fd43ba87490de2035c06a93331b0207cc1c683b7052e188c992533383aa07646bc807f1af6039c06a80c9053a4c4415193331a5d49de03f82dd0386035c06a80c90d3e49dc3a0873d0f8a1fd437e8775017a0ed41c68d81054200cc23c8d91095a4c929a5c4af1b854d26151829ca68f1824701534581ae4d0e06a862ea6830a846db470982de1c24601c1db1b7d1fbe40487ef0c7d1c26601816f03aa1c246cc52ef81224bbc3a04709869a0b74384533f83e60e3499ec2a305211c26084807f0386018c34f8dc3267a371c2c3856d0a2a056438487e90e7e4c9a99ec1c300c603ac25380bd0df21fd439e9326980705bc6da4b4f8d3e2d3c1d383ab176d2c5634f8b1518060ec45ba533b871a0ed299cc5871c854cde28a85790ad94cce01c9332a66b17043195333833e0242998ce11056a3792997c6331c494cb616c82cf1c2d4cae69992e71aa54ca61708e10a4ef0354064920f048249dc6c0532781aa0324907824124ee36da927d24f04892d3e34f8b4f07522bfa992c62f1b2d4c8e70b834d1b054c86173879ca63f190c5be5231802a02f491886c68e971f143a5531d83ae0daa98bd3171b610ad60fd82b4a637036426d531980da07642938162a62f0e34708531588f23872989c1fb058d1e563bd8794a623021415b829ca61f0ba431752a9a55202f2986c6f701794c2e6ff838d1c2d4c2604489cca60f2b1c1e842b581120ad414f53058dca1bb2981c38d05214c060e992ff85ce0f0a97ec0810521492692480bca5f747ac08881c0a5f30ea41e652f785c60a823b5c8090ed54bce8f5811124d24b7c6a781711af54bc63a592ef8f8a1bc2563c7fb0f01273610082eb054125964e68ac7025a25924e6c12b025e2732974c74b002a)))) (q (q (ReplayFast.packedGroup 6 0x4d4445782950aee0a8c06384bb015635329c5d38b2726399a9c5cdd905b201fc0e68063017a1be43fa87910dee201c3a387150dea20143d1838d01661a7c9479365257e4cdc2b982e926094d9605980630d3e11146f7843508ae145414b857703e612ec6fe53378166018c34f92bf0aee15cc28a843b0b8218cc982c5871cd94afe25984bb1cd937be031869f088a10d499b84c69bb3073403f869f1bb2022c25b847508f211ec01983f91bde47dc98a82a1053e0b8c15193051cbe386c72584a9007a4ae495f9364a60b12bc2538e53076e1e2401e9305012947de045869f096e11e41fc83a502f21a9435186a11c0e381425784a708823844705920b269e34e40de82e91b6e0f9c0cf8dff0796266a6f7c69f016612dc2bb8515011611e41fc83ed004e00cc1d2806323ee273498a82a11b2a0b8c05e86f50df220143fa86e10f221e246f7938b1be137be0318435087611042e68deea3ef1a7c25b808b08f20fb40318e0723ee1e443fa86f9017a0b349a792289bb34e6492593a705c2073403f8063017a1bd437c88050fea1e8c3c88dd92612382470393ada612018c34f83f323ee12cc70584452757133499b8434a3ef02cc031869f0aee15cc28a8435088a4e5a6ecd3a705c207349d5817d1bb2073403f8df105c2018c05e91f701a24e2e04486f90fea1cf437a88050e9a0b8405980631c364d94151829f005e07b41208349069a05846c7536585c20bfa8fbc089053a0a8c37a88050e9a0b8417f8e1a9bb30224170807f039a018c05e86f90fea1cf43c880b308aa37cc3cc8243048a07b40098349069a0a8421d8d9101a24d9222ac07f00c602f437c87f50f2202cc34f83f308aa085406c85770ae6145421a84451a6b161c6fb421581121bdc40386c70dea201439786e100fe018c14e82a10546007401781ed03f6373401d8015042a01d4082832d0882356c8fb8dee88ab0fcc0448063017a1be43fa879101661a7c2e6843b0a2a15dc06c82a103da1c220bec08900fe018c05e82e3056a4c4414e82a1054607b40be8e550dee201c36386f5100a1ba403f80631bb2350c01d845482fb01fc03180bd0dee201c36386f5100a1ba469a803b271637cc69b83f302f94e2e031938a9a6b1bdc40386c70dea2014374807f00c6376c69a83f3007205f60be8090a7570b8403f81cd00c602f437c87f50f2238246f38e07275302cc031869f07e6173421d93610a2a382c2598576a74f4e64733924b1c2202244e683a51b2a073403f8063017a1bd437c88050fea1b843c88de51cbd4e9628a86c89bcb02cc34f83f31bca111473693a389664a262c385729bcb022405980630d3e10d403a8515007200ec2bb8d4d1bca036494453a18df21fd439e8e11011227346fe83a51b2a02cc031933105c607bc1508241004a00bc1a4834d02c2365a9ccc4bb27324e7e179862ea7334e4c9cd9399273a395470384a51ad239629cec4ab094e38246b48e62a7370b4c16e8de8a73312ec0e6807f00c602f437c87f50f221cf49cc8e0724f20bbc99a527980c637c4703808905de49e29ccc69f016612ec2bb85150ae6018c9ca83f3087610d42e084450c660bbc9cbc5871c154e567048d6905514e4e25d930ea72304249c7c34d0d914e360f9938b8b9a1c229c4cbd30c3a2f329c3c5c3178d4e162f593838b9a2f1a988c2e3262111569b4809108aa05f60be80149a830a9c6a053818b864dfe1308e6aa6fb09842f04d419a824da29bdd3531b8d4de671f937787860f5c718537581664db66f6936d07854dce1a483c6a6a7022c34f9352a6e30fe407a84a0a6a712c407e935308f14dbe2e38e7104ee38f29b6c3d71bd5391e1e08e468f13018c72f87891ca54dae30784c8a6d300e404a53678b9a30829b2c51502cd4d769ae8290a6bf018c9af5361894a018c1f99360a6c7018c9b0c445086d4d7e6eb8708a6bb184414b533d81120a84012933ca6b735141639359854e4c9299ec6a501120a7415080db03f64cf29abc51502c54cce0319332a6a7009c06d534f897218ba9a6c2f50c5d4cf607b82caa62b022417782a100661a7c25c8478a5d3170438442a980c638247318089139a0bbc07582a89b830b343174d69896a0fc6177862e85530a842228df303f60b746ed80bd007635a2059c0d501ae075415480df01d602cc6988dad241618bc9a743b79a9a482c73640b3855203a407383b71b7202cc9218dbc81670aa407380df1a6603ac6e3920b1b8a0edc9848db7268a372c304869f1b7e02cc1c683f11762370422a8495172902ce15480e701be34cc0758dc7241637141db93091b6e4d146e5860901d236e405981d5248e36fc1c681d91af6042497482551b654ba6031803b03e24ba414b52dd9b2e391c08492ab871a0622941ce5f1b86492c254819f257148369218e00a3ff4c247004e238dfe02f2231c609251e118a6c5c7f50d950aa60ec82a8881b48a420642a98552300e9418dc2881b380c16d8e4685530aa40ed8c0302de4d32154ce23268a07541db9309248e070c0319229017a0aa42064d79817a35a637a88050dc201d2206d34503aa035c064869f269e11e46bc83f91b4d0aa61db9309255610340ea83b72612491c71181c300c64d1491480bd0dee201c3a3871505520e340c1800f05220a8c9ab4d4f8a2214e26a0c47b08e910360ea83b72612) (ReplayFast.packedGroup 6 0x11bc9bc85cd26ea0b6c05e81c51b694de6031817d0d3e02cc2bb85150ae615e405a930f1c8e11149b653758d3e1e642e6808b08f2379c01992f6a6db12bc948c47f087111be257869f0dea1be440287f50f461e442638435087211ec1f6846f0f3149f622280b502fa4c3c72384af0d3e02cc2b985790aee14540318b8987e610d423fc78d100a1e8c266417d816a12ec0be8e3f057202cc06c80b526f205f605a84bb096605f472182b90166036405a84b302fa390c1e183d71c6d05f605a84bb1c8e12dc251807f00c611140be82db171249f49088e410c122f340c080bd0dea20143d1847f099149f625d84b3171202d4723817d05b6111425b84a300fe05e403186510c9217ac93e86091c6602f40c08bcca4fb02cc0318e1d0f3249f2719c6f90fea1e4437a88050f461114031936c971302d425b9291171239049218e3297134dd405a84bb1c8e05f4304844517114dd694884b701b202d405993751c820f1c1b1937f9b8a05bc6c85375894601fc05a84bb1c8e05f416d8063030202f437c87f50f221bd440287a3088a4db634f83f327554a4605a817d096e0364059929126da39041e183d71c654db625d86490ca217ac05a8e4701b202cc3048bc70b9a4db2948c0b50976391c0be82db096e128c06c807f0166018c0c080bd0df21fd43c8873d26ea07cc2e69361048e4dcc720417d816a05f494893092422380a948c4bb096605f422280b51c8e12dc25180d9019a05e432886490bd60a5414e82a308aa0604906d389179111565cc807f00c611549038e1c97330b5416f8de8852b018c0388dff1bce1734948417d816a05f4984920d1c0505f605a84bb1c8e12dc25984a300fe018c32886490bd60a545c987a502fa4c446f382df27524a2c36b417d82fa071469947a58d460234240849d0f492e4e3cc8bc88f4b2e545cc86eb8c3a2e4a14ac0b50946036403f80b3030205fc375829502fa4c4470183c307ae38020bec0b50976391c25b84a31a7205f469b46eb816a12ec72384b7094638246f9817d85be05f214ac03907e6120404986ed0dd61fd440387910f4a37ba05ac29501ce02d46e15365869a4d763048b06a50712cc72c40b5852a039c06f80eb1a6602140748db91bb20e3406e80b3016a394c727920b1b8d394e03782e501b502d625b80b49c9f1944324930f0bd637146e58db50c124e0a1dbce631cda18241db4dd99b6e4c4469949879a924c4470547459c224c446a640b5852a03ac06f80e9016a018c25984bb257e398c7108d4907e64c44705838d0c120edc23188070f1e1d149c084368e8b03a40758e21088e4dfa231c7150e8e1e6c23143b78ca219249c28df6852b02cc352869f1bb20a2416c838d052a12dc2b99365076e1d149d98e1b130e4ae49cf9391011a0a9c72f8623058e28ba4c3c4a9275d1d16045869f096e11e41fc8e4b051201fc0bc86a50d4637c44c3930f1c361d1495c808d054e0b1c6e181bd033e251a3a2c1f3007a018c22580750dc220143a2935c930f12dc0bc86a50d46397c25492b9011a4a0c0de8994876f4d9414a84b71bb20e3425784a7076e4e7c2c5c08b0d3e12dc23c83f907da00c401380b30ae6161c16c807f0166018c6fb8e4f03e600f422080750dc220143618739002a483c084834902c2364a1dbc08b0d3e12dc23c83f9016611d40bc86a50d46394c2c583b70882372c0de8986a6cb1a7c0598295096e15cc2bc85770a2a022c23c83f907da11d423d8dd905b2073403f8063017a1bd437c88050fea1ba43d1879126ca392c01e93b11be24ecc70d93b525720a9c04a53b58896131a9d9c08b0d3e11e41fc802708ea0b949a980db01ea45d29d8c29501161a7c25b847907f202cc2b9847508f60fb42bb85151bb20b6403f81cd00c602f437a88050f461be43fa879126ca4e9e94785271b1d4d960318def086a11042c38e4e852b0a549b28e551bb20a549b2838d08ba4e9a9d7d39f1cbd4e9e251939127334c3c9255391874a1a943508e1b1b860f9c9c5c3cb16f94d9634f80b3094615cc25584a726650a566ec82d9039a01fc03180bd0dee201c38a87470f360a549b284631ca94d9614a8e651cbe4e7c9b2536b85ca18ba9b2ce651bb20b6403f81cd1be207cc9af8e5ea5d3018c974528f839a01fc9c84e658976397a14acdd905b201fc0e68063017a1be43fa87910dee201c3cd87470e2a0e34059869f052a118c73285770ae614549a8928f08694d4622293338b0e398a947c74700fe004c30282969ccb376416c807f039a018c05e86f7100e1c543a3879b052a118c37a88050f461b841c684b31cc61114999936b052d187e031800700e9118e1c682d9039a01fc23142958c3e0a5473388af89764e7a14acdd905b201fc0e68063017a1be43fa87910dee201c3a3871501661a7c947829501b20bcc2bb85730a2a10d422293048c3f22bc6ec82d900fe073403180bd0df21fd439e86f7100e1d1c1c693511be638740f9829124ea0a942e38ddb0c3e39929a8cdd905b201fc0e68063017a1be43fa87910dee201c3a387150dea20143d1838d05120e94059869f251e4d9495f93370aee0bdc28a8dd7087522be9c582e5052a4b2473342959bb20b6403f81cd00c602f437c87f50f221bdc40387470e2a1bd440287a30dc20e34059869f251e4cdc2228def086a11ec22b84810a2a)) (q (ReplayFast.packedGroup 6 0x2f437b88070f3638c423280b500fe4db425984b7257e4ca473152439c06390c723935326523902718c46505ca02cc71891ff839a4a42718ce3108ca02cc17283c706c6490c9bd4e319c6211948ff939f26d638fa487c90f1c814dae98480b501661a7c2b98e5f2766381c1c68bb12667182472a51ff9c62119498480b500fe02cc031869f088a47fc20680bd0dee201c3cd92ab1c06391c994857327663902955c6f90fea1e4437b88070e2a119405a807f0166018c34f85770ae614549d9843526ae004495551ffa6d61192718c4652666490c8ff8e30a6f7361c0b78dbca3ff4ccc23280b305ca0f1c1b183a5252202d403f806309760f0425b91ff05b602f437b88070f364dfc994c3f3265147fe232924323fd4de60e68e3ea6674ccc71f846526124ccc9bbc0b50d3e381c99fc38d17654cce232933f039a4cca99fc465261212ec20680b500fe018c05e86f7100e1e6c9bb8e47096e39041f9933ea6ef119498484bb081a01fc03180bd0dee201c38a86f5100a1b8422280b526da0e349bac189000601d29b6c4b726af1be43fa87910dea20143d19309275a3822999c25d1c5111fe71f8e0708fe395293ec6f90fea1e4437b88070e2a4d849b1817d1c81119605984652666128c93e5333a6661194059927ca6674ccc23282e701664dda9a3c0b305ce0f0c1eb8dbca667119405982e707860f5c99981c51b794cce25d846507820b9c05983c307ae37ac059846505ce0f1c1a4807f00c60b7c2e6924fa49e02f2982c2d7241d119623293051c8602d4259930f266638fa487c69f01124d1c48753339c8e37b434f86510c924cca982c46526ae128c987930510431a7c25180b310414c1634f84a3016615cc2579304a6af11949ab81cd00fe018c059930f1b2a02f437c87f50f224d9c69a869f10414d9e34f80b3260a15ca9abc0b50d3e194432484b309764afc9418df7266717ac6f7c5cd197911fe1c68607176111966f784651bda02cc34f93330aee15cc98785150af238fc222847f0c3d4cce05a807f097612dc71f8e471c8217341f99361267e4b5e3c78e4b900e1e6a232c4651bdf128c25384a9261e397a232c465261e365434f80b30aee1454987807f039a018c05e86f90fea1e4430f93a71be11bfe04584748c3f018c22286fe88cb073405a807f00c612ec25b8d95017a1bd437b86f9100a201c3fa87a30f361e442328df11be637f41f992d71bdd119603f81cd00c602f437b88070f361d1c37a88050dd212dc06c80cd016a187c2228e651caa392c23284610c12001c999461f80fe073403180bd0dee201c3cd87470dea20143708649097619442f584b701a602d49ab8e551c96187c230535780fe073403180bd0df21fd43c886f7100e1c5405a80b30d3e4d9c1c68189175e040400881090b9a10d49ab8d96a6cf01fc0e68063017a4d9c9d0535580c602f437a88050dc201d40028708a67f4ca42308e0309024c4469f53339c0e4c4414e8d4305460252725c2dd018e033403f847b08fa12047258d432622015c703933f01554b5e99484811b8f379c9888d368dff10d421c83ed07e64e143cc8e6688df34fc9888e0282fb073405a807f00220fcc0c4838d272902d605980b502fa037407380e901be03ac6df8db91a660b9c1e180851b8e0f5c259937482fb1bfc237869f016605f4410c5730b0e39623c6ce4705ea02cc41046ff8f1a4b5c90886fea5af02d40be869f016615dc237878d273e391c25493090a2a01fc17286ff078e0d241b192911c0e363c16d92d68f1b02cc0be878d0dfe0ae493ec69f0aee195432482e707860f1c1eb852706dd1e360be934d0dff11bc05a8e3e88df1a7c059817d0ae602d43c6846f0dfe484499c46ff88de1e340be80b500fe018c37f8e47095e34d45cc87910fea1be405e81c5057236fa37fc46f0d3e02cc0be8573016a4d3499c446f8f1a1a7c059817d0ae615e42bb8515016a01fc03184a7088a11bc984939f1c8e484470182db099a1e9c3d487f50ef61e4437f8439017a06049c4446f888a129c3c6869f016605f42b985790aee145405a807f00c62e247238b9924fa060405e8e3308dd49f69c4936c9713111425380630c5e0b3417a82ef1c0637b40f98b89086a0fb41f993851c812e263c987c50e82375c121478d8d3e02cc0be85730aee02d403f80630f1a4ecc1728b8926d6391c9258e4f05b64a4405e927d26654a460bc81c5256236fc1b183c6a4fb0fcc28a80630df21fd43c893550869393e984869f272e15ca5c4c78d05ca02cc34f817d0ae64ecc98485770a2a02d403f84a70c5e391c5c48e411c120f1c16d8dc506920d8c0e292d71b212e26031817d0d3e02cc2bb85150ae615e422284a71711264e2e092908f1b05f405a807f0166018c9878e47095e49f49bc8d350f221fd437c80bd038a1e346e28dbf05ce4dea3c6c0b502fa4c3c72384af00fe02cc93e937900c634d43c887f50df202f40bd8181038a1e3440286e902f21a9435184531c9e376404680390126115c0de89929a6b12bc34f80b30aee14542b980631a6a0fb41f993850f324d4421c53858d3e4e060458478a6f30b3416d82df1b2a0f0c6f38df707ae022407e9375a3fa036a69ac4af0d3e02cc2bb85150ae6018c21d85cd1a6949f605a817d261e391c257869f016615cc2bc85770a2a01fc031844524fa) (q (ReplayFast.packedGroup 6 0x187c03f806302fa365405e86f50dee1be440288070fea1d3438a87470e7a085414a8e3f016a001c9418d95081a01fc34f838d176206240078291054e4ae4154847f8ea637f2154c40d00fe02d41c6818902021a7c4538bb70166018c907927506920aa40b092dc852b085471f82151be20854206807f00c605f46ca80bd0dea20143a6861f016a1a7c23f82951cbe3314154c69f0c3a0aa45d8447f842a381a14ac089017a1bd4402874d249e1c241a481ed169e0a7c15182fa842b001c206807f00c605f46ca80bd0df21fd439e86f7100e1d1c38a86f5100a1b8430f80b5052a085423f838d1bda1dd4723447f8c9219442f580b500fe1a7c5d88bb7115606240c38baf001e04140cd861d052235dc3c482a3054e016c6a680f7014d08560be8d95081a187c03f8063042a37b47018e470112173423f49938546481a10ac0b5000e05f414a840d00fe018c6ca80bd0df21fd43c889931bfa379c69a80d9096208541f98df2932702d4232800702fa0a5432486510bd6103403f80631b2a02f437c87f50e7a02cc4c98b89267a031432486510bd602d422a80b5000e0a5403f8063017a1bdc403879b0dea2014370869f0f1215c473383f315492e2634f8e1124c217345d783b1197d264e05a800702fa12cc14ac6490ca217ac34f8df71bde39b20bec007081a119403f817d2486264c9968b9317120a546f64b8980fe018c05e86f7100e1d1c38a80072486187c05a869f071a22ac0c48187001e066c14882a3054e0a949af8b889727001c206807f08ca264c996817d24860a546fb4993800e10340be924307e2381a206c1cd038a36fa0bec17d081a1194996861f016a01fc031869f017a1bdc40387150e8e264c6f6838d115606240c3800f03360a4415182a7054a2e2669b92af1b99264e37c87f50e7a12d403191ee881b1194996861f000e02d403f80630d4a1a7c32a86490d4237dc72181f3039a0e342068709054a171c6ef8e6b04e20dac1f18b4f16e905f605a807f00c61a7c4c984b51ad2370470181cd017a2e6437b8441100e381438a879b0ae205f43179395018a2a96230847b09ad264e30f80071bee382c72182dd01120bbc150829d039a07b4151840c8c3f11940038e2101661a7c9d14007800e128c25384a91cbe4d3425384a91cbe128c31782ef1c0e02d4186c69f267e38fa003c465061a0ae4003447fa40e1c241518aa485530ea41804007800e0aa471f9309000e4dda154c30d000e02d4154440d80fe018c05e86f90fea1cf405a920904820d245a742a98ca219241548e5e861b4b4c00380b50d3e0c34984939f097211fa186c00726f2001c18684bb00fe10346f683f105a20a54701440d800e0c3416980b50d3e4cfc00384bb0c52170403f8063017a1be43fa873d24f10c362328e1a852b07cc9af400788ca02d43288649000e0a54908830d055317ac22a4295800e0a5422280b50166018c34f82a9039a391c2bb857308aa14542bc89928553001c1549309081a01fc03180bd0dea20143d18295088a02cc34f84cd0af215ca154c007052a02d403f80630ca219246ca85eb05522e4c05e42a981661a7c37c87f50f224b3430f4007852a4d3414a939f01661a7c00381cd0aee14545c44007852a1114232807f0166018c154932d017a1bd437b86f9100a201c3fa86e10e2a1e4439e8c03071a37b49aa920f00ea17041a480070c6610d4068851502ae059c6c442a988ca0aa46eb939b05a237b26ebc295088a01fc03180bd17324c54177933524f92e6603f8de71bae4d52154c4651c2e37fc98a82a8852b119405a869f052a4c2425d9211173207347238e03096e3796720860919812e6605a8465052a4c2425d9211081a111403f80630d3e02f437a86f70df2201440387f50dc21c543c88b9918060e3472386051981300e05a807f00c64dd25ccc69f1c223314660861d26c212dc7044295816a194432484bb0bd60a545c9c1cd1c8e115634f8cc51982187465e429588ca12ec15c84650976115414a828900fe018c05e86490ca217ac2228b991bda37f425b838d1c662e4a5ccc07f00c602f437b88070e2a1bd440286e1016a05e49aa80750b9a000c7239317031111566ca8b9906190a5623280d9019a05e425e844509760a5414e82a1054600cc03f8063017a1bd437c88050fea1b843d18791180611546f28e669807111434f847708f6132214ac6490ca217ac14a8e10921f4b3c16b8de8855312f423280b500fe018c9cd82a9017a0fcc37b88070f36119c307846088cb02cc232890f1806208460184a305ca12ac7189353273138c634f8e63276615ca601c4a30d3e129c252857327663952487c46505ca02cc8ff846505ca02cc727890f078e0d8c601490f9c9e38c423282e500de02d405992830c5e4dac7218e4701fa4d4c48780daa48712d472c4e4f9c621194172807f01661a7c92183c706924aac98783c1266e04242bb8e4f0a2a0b6c36452aba48611947189309016a01fc03184bb078212cc25b8e0b1cc60b6c9555291a52202f299bd24308ca02cc17283c706c638c498480b500fe018c6c98d8126a60b6c6c892ab817a4ca4948ce4b0ded490e718846505ca4c2405a807f0166018c34f92910c5e103405e86f70df2201c3fa879b0f22490c955857327664d5c9a883f326524cda948c465261201fc03184bb081a) (ReplayFast.packedGroup 6 0x36a49348199022211d223cc0b505521a7c04580b308f2264e0cc803122fd11e69cd83f1000e018c6d88da11b3a4ad425780e9096e4e141fc8da708824d54369800b04850fc600380b300c612e498a938500620fe48f58da71b4236a46ce8d9f007a110407480750dc2201439c91ee85530fc472a82a908f24c245c9869f010e02cc0cc811124d2001c0ca930908fe2c54304816d1ab911e61f88baf24d211e40e78d8e88f30fc45d7869f010e02cc0cc811124d22a941548d95016a0fc45d7808724d21a7c0598199005e044423c8b4f132612b4252936693270e2c34f808701660664088821524d22e64041806313252e666c1816d1ac10fc615483f1261220845c94b4f800e0654934847f0d3e021c059819902224b7a23fc47f1b2d229e70e8dff0c1238921f8c0b5055236541f8882181664bca23cc0d90542229a1f8c6490ca217ac92580071b6236ac6ce85cd07e22f241d98ce887e3173404180071b4203a4031870924aa07bc6d78d9b04e2368a154c4bb273e12ec1f89269061a12ec1f8808724d202cc34f819902220aa46bf816d1ab50aa625d862909761a7c05985770a2a02d41f8808724d208540cc81110c5e0bbc080939b00c617044109275010207cc3a092e90f8a1c2c1548d91069a0562154c6550c920dcc05a8007032a1a94350845d055111d66c7816d1ad90fc60038dab000e0fc46cf860703290c360e781c91af505f699692771bfd02d6003819501661a7c9c980b51b4a391c0438199006205f4304917f1c8105f605a817d05c6380a05ad39301661a8c34f80b5169e4c241728789061a2e4c25e808b08ea11e49b88e52969f02d400380b30d3e2e645a7808b08f236a40188198969f2e649c980b5000e0654059869f175e021c93481990f1204441718b4f2666382434f8087016606640889269000e06543048820975f001c6d44b99a726365405a80070166018c34f85770a2a2e640458479006600c41f691eb1b62367495a84af08761e4c3e2874125ee001c03192751b3d2e6605a869f016615dc28a93931b2a4bcc925800700c636c46ce8dab172617341f982b50876366c3c981ef0f8a1d0412147898d4a1a8c34f87889727001c9974b8981021b22186c007032a02cc6d68db126a64b6205ac0b501b20334003819501661a7c25992bf096e36b473181990c1200bc1508e0a816b02d406c80cd000e065473284b726660c32453c007032a20845a7860915492086038923e816b19249c988a724d202d4069869f019a02cc0cc802f0ca203649be8820816b0364066869f0166066401782a1022249a40038195096e02d40e78d971b2211fe3048d80816b48a40038195016a261c23f85cd169f365c58ac16d1aed02d607584a3016a2a966c8816d1add261e70885cd1bcd229e00381951b62229c98486051b3d229e0038db105c2111407584a3032a36742e688a7096e4b62453c00700c64c4494d8d3090431954324825304ba0db23cdc2dd1bcd1e26043922f0332008c08880db0daf03d40e0458ba4661b82232c4b5261d05f600380b30d3e3694701808702f90c3600380b30d3e36a4703817da4da066205ac06301061b5c9b04007800e039c0748db9016a001c0739346816b001c07480e71b72119405980b5000e03a406f80eb02fa0c3434f86510c92162c17293530f12391c7208e3f0c12098472285e10b8632ea3c4c0b3016a001c07480df01d605f4186858b08ca037434f838d115612cc729458b88ca02cc05a800701d2037c075817d061a1a7c2c58d3f1c8e482c6f247539bda391c34f86510c9217ac71f85cd1975162e059800701ba1a7c05a8465071a22ac45380eb02fa162c06d8bb71762195432886490bd62ebc30e8dfd1cbe171c738830704ee0dac206458b8d3e2edc5d886510c924a0c2f58baf0c3a4dbc6fe4465800e03a4933800701be039c6ec430d8d3e19443248e211c8639b44c3838d17622edc304861d1cc62ebc25b8e310bd505f60be84b5261e001c10ac0e924cd05f600380eb01be03a405a8e211c86261c1c6817d04ba38da0bec2e90d3e194432492cb175e179c13b8e36800f119400382b9000e05f4251934c800f05f423280b50d4a1a7c35082150b160a54003838d17622edc31183e71b960f2c5ba400782fa162c003830d1c8d162e2c5817d09461d4a2c5c215000e390c72c817d09464e7c00384ab0b16398a206cb4f162908560be84a3042a1d4c206477587962c523a9c0b30c3f1a7c944440d82fa001c736830d895e208214ad26b1c4908560be81871c06381c8fb939c830f128c1f8417d88ca05f415c92d302fb02d410a830d042a061c003840d00fe018c30f846502fa4c2493b80bd0dee201c3cd86f5100a1ba405a869f052a390c72393291c82022c90584b11a8234fa14ac215016a0e3434f8bb2842b05f49848e01042a05f49848e03081a187c2329277016a02cc35286a1052a0aa65a783e716290a56984807f0d3e0d241b08d810aee04249d2421582fa4c2400384b31c15061e003840d00fe018c30f846502fa4c2493b80bd0dee201c3a3871505e608540c38e43096a18cc2e085db1c7e4954722418785e6001c05a807f0d3e0e344558189030e003c082819b05220a8c15382a525b635c46a48ddf273e016406380a6842b0bcc9848e0b096a18cc2e085db1c0e4954707417d881a))))) (q (q (q (ReplayFast.packedGroup 6 0x33d2237c38d000e34346dc8d3b033e251c155846f1ba11da60e6807f0d3e37fc69c8db7033e038c1e5872b83d626a44d0872b08ba49223a9c6fb01791d1634f8b75144e0f2c1538d328d9b1294366446f84de3852059c079016601ac956846e8e2b129405e80f101de36e2380c0f3254511be34f86550c9212ec186c5770a4e0dcc18640b3a736073403f80071a0e348c6848d0d00ce03c425280bd0df61fa43bb81cd000e1a7c67f83cb097615dc99d834d0a4e33ea03cc0790192035406180d7038602cc6d28dab1b3a020c03382dd08de4cbc6d882b526220a742568d9b1a620a8c0208701030203846cc470188f6120426b8dac88df035c987430d8d4a1a8c24e81bd0e020e341868715069a37dc6da846f1a6d1c566bd8d9308de34ba380ce0b1b6e379c69c8d810902067c1a6897288df067c2408988861b1a7c5838aff08ae2be2059c0b3000e02d2059c64900f2035c98786510bd619540598df31cce1e640ec8700816701e406b930f1b2a192432885eb24964a0403f81c301aa032435286a30caa1c541b9874501660a2415a9311053a0a840de82a303da0c342378df11afe36d46e38dcd07e604240cf804101c200543c6809088df0d346c78d7b1a5e17340708708861b001c237830d1be2341c2e182791bf50c36237830d04f23972237c69f160a2d2c0bf897c861b001c68d8cf519fe17340cf897c8167192432885eb01660c3413c846f1be2379c6fd838d0c124e1a3a2c6490ca217ac00386a50d461a7c6948dfd1b2e397c13c834d1ce2171c5828b4b262e05fc98881bd12f91c560ec80788e030dcc6c8834d16bd11be1a68789071a3602186c70105530e349ae40b3800e34241c6876880f301e400380b280f301e414482a908de0ad46ea80411bda019c4108b651c8201fc6ca808905c60a840f68e3f07e60c346c481090396005436388070dee02f40708dbe861b001c689807901120b8c38a82a08553073403f882100f2022417182a1004a4c4435186550ca219242f5830d06e6243c24e82a91be636447338799069a2d743078b2e85531a8c988849d01120ad4171829d05460a84012807f039a0aa432486510bd64a040f682890e8a1d4c3cd82751bd51e6e351849d069a364c6978d8f09021e942e683b118d91d4e98882890ea6264c6e3879b1bed1d4e34f87531695264e2e68e591a861e6e2408b310c3a2cd23a9cb5d08ae2cba3a2c07f1b2e39b43a293311cbe04243cd42a9a4964a040038d1f121e0aa2186c6491042492c940807901120b8c150802f004a0a741519311056a1954487830d0ea5261e4c1896d075225ba487c0fd252d208603c84bb05c618ba3cdc3f3008212040728095002a1e366c586ec8ea7001c1548d1e8e2b00bc01286550c920c32154c0071a0e348c6818cf505ba010424080e503034aa404a40798ca2192403c9393265e07347208ded1c06391c30485eb1c7e1d4c2e68181178d01e60038079016b0aa468940798c924e4c32885eb0e2a4cbc32a80b506e60e3403c8df31b22399c3cc834d160901e638a9393265e0e3432a8649016a0dcc3b480f900d61a94350807904ea0134025929d07ca35444cc896d075626123c4c34d1b1e365c23f93828ed3001c6838cfb26ca34a238ad3930caa192405a83731c0638246f38d81069a1c0670886510c92381c2f589870c062d72154c2751c5102d69c9932f016a0aa223cc30701b50aa634f85270aed05f63048bcc816b05f49c984a3016a491c259928108f237cc72a82a9271a399a23cc64927261944923817d08f217ac25980c7016a1c046f68e3f1c8e17343048753178e05fc94f89fa8e030e3438083b7876e3962380c38d0c9219442f5928109461c043048463178e201c37b80bd01de36d42e68dc28e03128c063806d0caa19246fe8dcb03e603bc05e86f7100e1c543a38291054648040c18101061b0c340b04479800e19443248d071a26347c694838d0c1217ac9c18d1a861b09d41b542a99cc603bc6e24215800e33fc0778d2282fb001c68482751c0102d605a82d905ae37b205ac79b1c0502ce67e82751b45001e05980b5042a05f417883c706c6001c15492b1096e1e22003c17d016a484423c80b502fa02cc17883c706c64c243c48007061911e60be9309115e2e4a0bec17d055302d415482b887e31fa43804007842a001c0ca928b0c124aca154d2d30169085641080b3016a0aa4410821502fa02d40038d9d1b420b441f882b8861b12ec1e04215904202d410a80b305530bc41e3835d000e368a10ac0b50caa1924154830d24d2085423ad30126420f5c1b7430d81ce001c6cc42a9816a02cc34f86550c920aa416683c3078e0c34043926903320dbc01783d70542243c6e4430d816a02cc16683c3000e36741688b671b410aa6410817d016a0e940038da11b56367415484ad0f190aa60038dab010602d40598063017a490437c8b931b3e1fd417a873d25760f1a0bec0b5000e02cc32a864905ce0f0c1e383d70ed20dba05ac0b5000e4baa05ac0b501661a7c1548475261205f423c830d0d3e022c00380b3154a264c6d44aa58d3e022c0598993000e02cc031869f1b42491c6d880e9095e02f437c87f50f2212dc9c283ed07f2369c22092cd086911e625c939e88eb1a7c15480b308ea0c3625b85770a4e0c3223ac69f0552022c00380b308f2) (ReplayFast.packedGroup 6 0x2cc0be80bd01860edc03c40bd855201ac04386a50d461a7c917819902224a9c0e040b580fa038c1578041012102ce03c80b50166001c68f82631be609bc6ed81ef1c824e6c9348d9100ca0d341208739100a1d3432a864906e638740bc81950d4a1a841f38dc501da0f2c57a82fb051a0a8c1c58e08816711bc131827b04de49a414e817901661df46f68dbf1c2e39146ea81c701da08540f782d1010605e40ca81010222359c02280bd0e12090c22d8642817b171c71f40b38d421a941f39269053a19543248373010605e40ca939b081a117422f845708fe073c31180d5016636e46da8db3069a485c99387410f8a1bf436880bd01c64cac08184628167073c9cd9269053a02cc973861e816702cc0fd86cd0796373c90446cd9a7637446ff82ab00820602311d269053a4e6c23f80870d3e066408081110c4636d46d98d53069a07bc02282410c87005494c87408c471a7c04381990222073c9cd9269053a187e30f80ed07964824151838b02d6355c1528d5c8c3f05ac6b0447fa4d235ec6c18d7d039203b41e5920905460a941c58d8088df020c0bc819524d2021c00386a50caa19243508d131a1a33ec1698065039e0f9c52c8cff08de0f2c1c589cd05460dcc904845d0ee911be934800719f633fc237816b19f111be0038d091a1a1a949738cf5058e0a9c3038a6a816b001c05a825d04be3442232c08703aa243a231c045002905f60038d10816b001c05a807902fa03e41dbd1790553013404386a50d461a7c93f429d80ca019c6bf417d82f206549348087000e341c68f8cff19f60b740e4834d02fa34a43048d0905c60a8414ac02f042b07548f5417d8106019c00382e908ca348c10a84a5017a1be43fa873d02fa091c0f681f3054234220bec2e9259501e6003807902fa33f41318da282fb01e4003829500f20a741c6817d04ce098c45786490ca217849068e3c82fb01e498488af000e347c0be8d28853b01e498480071a12098c70042959a26098c71440b381da038469d4079816636ac03c8da5273636846cc8da51b3a0a542558da8852b020c07681c900ce378a148c05122dd02ce05980791c820a4414a8e29000e09ec68942959c8e37b432886490bc6391430192c0852338a414884bd0d3e4ce48b842918976385c6df80ed038a37b4168806700fe390c25287150dea20143d193431c86001c689869f0ae615e42668e3f0886230a0bec0071a120e340be4187855e038c90440b3816601e49cd81cd00fe1a9432a86490d420f9c0c380c901aa0a446f98e1d1cce371403383cb01da07641b98d9125da0d3457a8b23071a188c704934924110a460c380d501921a84352807907ce02cc32a864903b20dcc2068291053a07ec1548db51b9635ec1a684630c86115c14a42a9854619543248373081a4e6c0e6807f05520f2c07692ed08ba180c6fe806724110aa632a864906e637a4712932308c6190c3078295961210340bf83a9130e029459a42918caa19241b986a10d4a0f9c9cd8291052a36d46db8dcb1af60d341544295881a073403f83cb01da4bb422e847f00ca02f437d87e90eee180c0e68dfd1c220d3499d4291914e4c2c98f41878d421a9403c83e701664e6c0e68007030e347c6f98e1d1cce371403383cb0c3e0c3470e8dc501da01fc35286a30d3e35140de81fb033e03644d789a90ae6188c2bc9204830f1a84352807907ce02cc003818705220a541db830d19fd118e30192ec876f4e6c00383b7061a341a1dbc3b7061a073403f80ed00ce12b405e86f90fea1e441e580070d3e118c2bb85152436346a231c089000e0364259829d054649321dbc007061a34a214ad39b039a01fc35286a30d3e06f40fd80d90ae615dc2bc8515052a36d46e5934b1a66019c07180bd0df21fd43c8921b1b850a560e6807f079603b41db8d37033e20bc14a43b7839a01fc0338295033e353425680bd0df2350c3fa83f30b9a1e4421d42958d3e1caa148d39b000e34346f48db9052a3894148830d809603cc8bc42f780ce090a148c067039a01fc34f8d3b01c202f437c87f50f2207ec06c85770a2a49ca0fdc0890d4a48d414e41878d421a9403c83e701664e6c0e6807f0ca2192417b818703f601ac148808501e6036c25184b3250217ac186838d076e1b3437b88070e8e11bc0f984631bf911be14b86091b960f2c5bf430d9c2236dc1e59252852301e405986a10d4a0f9c0c386a3058e06f43b487450d421a9403c83e727361a7c14884b30ae615e4237429180f202cc35086a507ce061c35181bd0ed21a7c32a8649061a07cc033838d2736073403f84a30522201c37b8715076d0a461c6807f0e8e118c14882a71a991da635282c71b6e34e41e5819f129218444d441fb800e34a46848cff0c120e349c54187a736229c6f48dff26160a5471288ad179e2df41d58463100e1cec9318e1a816701e405982ef256e1a9404482ef053a0a840fd82cb004a0a8c9cd81cd00fe001c0c384bb01b603cc68680071a0e33fc52c806707964822059d34501651d166da93591a6d02ce03c80b30c3f001c68f86a50d420f9c6e2861f01e6012c00391791a3d187e7048e1d0d4a4d6a059c0b3096a187a237c067039a01fc35286a3058e06f43b4838d03e611bc3a287891a660a9c0718a2b052211748c347898f124c946e7804f22dd1e260038cff26b2)) (q (ReplayFast.packedGroup 6 0x119a361c06703de1b0a6c4c4ad07e6173421d4d8381c603b473c4d818ce21ada219c1090396019498692930d921b1c9288433048d35fe027917891cf17d462348d994de185467048cf8be617bc621480b90161fda205c40b119e1024473440b8816101c46c4d7d96fa456210ac215002910e683790710b8a410a1adc4a7088a162c21c435386a618e41ad4d7b85a20b547f64d6f854e35ba6bbc2cf05a23daa6b8c059029135be04892f125f935b635d86b29ad309c478e4d6781120bb406d4d61823a458a6aec2a703e64bf26adc05d0069355e2ce8d538d0a1972154c2cf05f60aa497e4d51895e170c21b4d4d83a2045c0b44d4986420e841a04d438a5210826a0c0f5015534fe8cf87809a770ec48f34d378aba02940e04d3585ce0f1a699c57d1a631dec4094d2f86120faa694c227067d349e35e86b29a47154c3594d1f8cd247a20a6c1110321051e0a6801b028d346e05282ca885317fc2dc441f883e007c2144d1787f21082689c64b0b71344632c85bc9a1b13b4289439387520e4a684c2350689341e20b85129a071a1c1b64cff873208bc1a34cfd862a0eac1ab4cfb87321aca1a1c321068533e61cc834099eb105c2de4cbf8eda467c17e4cbb8b3600d2601c07f01062c8c2718bcfa3821efa5e3c2ed07852ede0f4858097332e641994baf8b36166401a4b998c721a3a5c9c6610d652df656383ce96cf04fc1a24b658e422d3e09881a896970c5c1ca4b2f8ff61a3a591c4e30a851e76176879c962b019c3c9928d24324a4c00582f695f3153c2a44aa580ae02a2535c3f3088e28ae21b858b8b1601d2381c7030dd10ed60d1809084870b4c1e587ad04860ed2513c557038127367cf85cd1f29266602580a88dfb151437e4993818e03143174989823a06424c3c1d102c1190e32182f692e7168432e49498ab61aca4a3c2e70621230e1d0833e915b05242ad81bc914f024430b8092908b192c34e482f86420cfa410c06d03ae036a406c3dd0d6520261748310900f036426a48058ab21aca3fec2e703b6243a3fac145029a044c19f47f387de10d23f8c3fb08491fb617b8013086d1fae25d87e28fd30c5c1c742c185821aca1ecc3d90d651f9601984228fc70bd431847df805e08ea3eec135043e00d23ecc1d70f9f149c0b347cd86921b22372c6e500e91f16332865f07110a4e16792c705251ee617a83c48f4716d42124455854e0b3c04087a3000a11521fec77d079d0fee1fe83fb0cb91ede3bd857a8f630b443d4c0e300820abc3d147a582c61a1c1b54371a4a209021b4c3690c9e0dc205ec0670179115616784548f4701f492e40b380fa02ca0c3c07d030d060603e81808e13019c38447a180ce493a369c0690da51e7e04093028f37020c994479985ba4a3a3cbc06924c51e4625393628f1b01f49b4407580c601d20c1c07f030509060338240812b01f404a429381020a4a0c2c07f0309062603f8188886f01a421b409180fa024221ac069086910ee034843a887301a421c424780ce091a122c06704890566032815888c3020c230409380fa024a04bc07d012d0a5e040829688cf020c233478b8ffa1fc23c4c7fd0f6d1d963fe87648e1f1ff4387471d90121c72365c7f50d951e1e3fa87dc8e671fd43994785900a4d02361c8050d851df63c387848ee71e1c3b947618f0e1d82391c7870e451c4e3c387128ef71f3c3e647798f9e1ee23bbc7cf0f611dd63e787968e431f3c39047698fd61f8a3a6c7eb0fb11d1e3f587a08dab203436a47458ef61ea23a0c7c50fbd1cde3e287368c33201c30c46c7900e1b1a39ec8070f151cc640387308c7f1fcc31f46d58fda18fa30cc7e50c31005636a80148d971b2c00a46c78d8e0052361c6c300291ce603393048e5702248cc47158112463a380c059231911c60458470815f021405740ab810a02aa2dcc6610b710d0e3328342868b19941a24473811611ca23bc08b08ed094e037825285430224150429b81120a6a14fc089053d152634f854882c301b40b0416780da059a0b4c06d02d102a604280a8814f021405340ad810a02b20b2c06d02c9058e03681628b7f19842df45bb8cc216ea2dec6610b79144e3318512868319941a043478cca0d1a19fc665067d1a7632f869c8dfb021c8ad4193810e064a0c8c0870321065e04381968333114c0cc46fb80de454237cc0071a451bde0038d1e8deb001c68d46d1800e345a366c0071a19188e0038d088c3f001c683447f800e340a23ac00719fd11be0038cfa88c7001c67c445f800e33f222ec0071a25116e0038d2688ab460c149440d892a135a0dcc6c10d6506de0dc86b1036d0fa61cf82c287c30f840cf819d1e690f867b181a11fa90ede16980ed07960bea154d2590e8d0a762b9857509e61522121c7c50ef107ee1f486ab07c1066603c86550c92066493484748333066403c82e72405066603c82e70caa19240cc836f03ae0f0c0fd83090d9d07ee0fd80790c92066435286a30ca20a740de8243032a4e4c2f583c108aa2f340bf89fe853b192432a836f0e0201e40eb9244848701e4324865503320dbc0eb91fd05ce1a94351869f0ca206f49c985eb07824cbc3048de71b6e34e4703819f0b9a21144f0890f08ae12744df42158ef61e7a0fdc17d033301e417383d7246d02f6907828d242902ce16880e3241e0a9c977407980f2) (q (ReplayFast.packedGroup 6 0xde440e893b0d2220043888175081614da0bac06f00da01ac7508eab02ea105c0f0860104ee09c42e08ea51a6e3a7a205c4eb06f224ec34888010ef6478c42485590e221fe43ad840b02ee07a4462839d123e144c09f888305fa22c269bc1ef1c61247e6a784171a6e247c30a885e9d4f0de449d84430d2220043bd843d088a01ac4688f111a9e102c74b4461a5221182747d1c30d2139c61d491da9cd70fcc2304e5d819e008c8b14e5981a2033c1e983c49c7f0cec1ce838891c3034c067869f0ae5235e3ad833090bb217434848bb91763a04739819f1cfd22ee45d8e7903423ad245dc1a3033a39da418c445087a01ac77e851100da3a9c74585ed06f224ec34888010ef6102e0b5857c86f301ac20583790d36237441888bb088a10f477e851111a522ee34d8e58906301ac013801710623bfc71f915a906301ac0138017088a10f44184897a2b63bfa445c4e11cba47521bcc379081624042958e6b1116225c46b8e710afa1f1c8af88e1117646fa44bc023002e225c39e88d102d622340a4838500d63bfc2218f02911b01ac747488b911a222c44b873c9d1f3a5c2218e909cd70dfc7ea4a2b802600145154901819e034c2ba48d180da01ac75984431d59225e036844f088a41bc0b790b88e7b01ac76a84431d9d1b8e39e86e2906338fc77e43798046005c468869b10620de444b814911a523de47b84450896404a47bc06b1d2210f474748d380da01ac735489781a6033c29585749063234434d840b11ee225c4188445089601b482d911702da14448014831912e001c47b852b11a21a6c35e865f01a6033c44688d302ae15bc2a6919b11ae01b441881e52055225e47b852b11a2240444b81570d3601b40358ea691ef23448b88027002e17fc212869b11ba01ac47b891f08123bf28b8c40b11a217fc34d8027002e10948ad88dc82a305540a89230a2b711142259116a2a31b849198434a12b1a041be8df091a323447014e47825e141a1bcc68106f2391a839c3a506e5234606980cf0cfe15d2205c0d3019e01b403585750a56102c4688e651cd7236c7358e8b00da01ac838c16b1d4d39ae03688db00d63b22732c023002e05141d0814891b7236c0b781711f55236e7e7816d2055234606780d30aea14ac20580c111b6136c468487f848e48840ac484390fe398c42148d18d3601b4035838711a23b4c722ceb102d63a5246dc023002e0cec0a448d180da008c00b8e65206205b48388fd68817034c06785730d3e15d429585250cbe391434d869920e60e1c8d9806f004e005c21091511cca42fc85b90b1212a39ac2e388d111b6390c2054e6580da05bc7328e70a2a301ac7698f1d1e2a3c3c21f8e70a0e71a7c06980c123661352722c0d30182136c7225071870a052245dc8e1075622ea3dbc7b70d71204e8df87b78f6e204a7eac0d1019e01bc03683690d0237c41e14f77875646fc7b5c3cd1ec71df440a4f5f874634da445c89503d2222a7adc4db1da539c646b81e9117539b60b781711f6539ae858844d217d399e199919f0f953996836844720e5398e1d091669cbf15443594e5da34a13fa72cc06d00d6416c77f8e5582de4292727c2351a23344419f4e4780de01b4190836e9c8b01b4035905f1e0205bc8534e4380de39062cb85e69c7f17fc2124e3781a6030426d4e33825e475a718c2d10e111b4e36982f69c4b46ec1e74d6f83de1e7e16f82f68e97031c06286328e371244238c3f908e11bbe08281a1030915162a2916280070e3415386ef0306000c0078d6e8ddf1c6c38c874b0dde1e7c00280909adf0b3c6b74e21839604240ac4e1d89ea386e200865c9c2f0b5c1234e1596fa1a42708c60f1665383e5cb860f1799382e637861714cd31563078c6a9393183c62a486d8c1e270a41ac835025604bc4e4483592c204b4561482590da2094097883490db04b4095886c9c0f13ac343865c9c0b1afc8c04db78c6e18e46db4e03870e37c268bc5b90b6e017468b4dff864a04e41a24dfd874602941634dfb87560f3a6fbc057015d37ce33e8df18d7a1a726f6cded10c537be0428089046a0b226f6c08501120c246f5c227058937a611383469bcf18748314de5810a45ea6f1c12d23ad377e1cc833e9bb70abc7bb4da1819a02fc04580851b4118fe31f877709fd37662ae849c91d3185c4744dd79f9e3efc0cf8f2c90bb1fe43ad82fc90a721744294dd5825e374697a833290bb183c42e4dcf84560b126e6c31502560cca6e3c39d010a021c6e34dcb87621d9a6e4c7f90eb62bb26e3c557037937162f685b891d318444744dad89c61402438c08b010e15346d64839907204b40958870907320a409788389b8719ec8d84dc1876246fa6dfc75f0eee475a6dcc4e3025e36de2808db5866636ce3b087b2915b02140148019010e22b40db4dad89da15226d3c08501120b226c5c5d70cb929ae1cf8d8a926b12ac5354863926a18444314da586120b1a491c9230c1a24d26c5c22705911b766c586dc86af19bc1ab4d8b9b163f440d08f5e9b1f46a440846dd9b1e41ea1abc3570d1e1b744014cfb8cca33ea6d0c4db0939366e04580871b3313cc2a44d97805203240b04d95834606747ad478b8f1620426c9c39b1a5d364635883ea9b1f3f040d18f549b1706740cf8f2e85671d6c1598334840b080c102865c88cf12ac1f9843b25ae) (ReplayFast.packedGroup 6 0x198c28886b31d5606bc71f8ebd069210ca28dc66302911466069806f00d6009c9c2835183321bda18fc06b0d9a3bd468581b38a221462086c20f0b12160c00883f5016e042c068806f00d601840118017004a1be46908ee91e023c7434d810d0a223c3c359833b0286066c1d18e3f03660a6c1a48e7b1de2010c13b80b31df104360358d210df216242c18518821701ac0138017088610fc78786f90a2210842c48ea6816f0fd4107801100d6009c00b86f51e2a162405b844907ee3c3205bc10b016e033c06992cc82170fd40358eff1e2e1a6c10785890b06004468c86f5021624142948518821702dc1fa806b041e00440378ee500da3ab406980cf02160d441a6868b0ff21fdc2d3915f23b615dc29488fb1b5a244a085c06b1dfe034c06880cf0046005c0858f090aee14a40a4837707020f12085c06b1dfe0e9406980cf00de01b401180170aee14a42928149066e0dcc447889f1a3e224a05bc3f500d63bfc78b869b041e3b3c077806d1d5a071c0378ee500c2157c38d80b7120a241c3348c230ff21fdc8af86b90d6a0b741a684a90d924a4c007810b021a49443f785c9048d02de03583f500da3ab477f8ecf1e2e1a6c06880cf02ae02dc44d831f119209dc77b83cb07863c2218fc06b06f63bfa05bc06b07ea004477f820f1d9e3c5c34d855f0a6a1444786866d0d161fe43fb875b22be1ed4424851b09d201ac78b806f1dca3bfc05b82d104ee3bda05bc06b00da3ab40ab8eff002202dc35c889f0b9e0c7c44345cf827e0dd442681e3119902de035806d1d5a054c00880b712821c6c07786b50952173a38dc06b010601fc78985471d7d173e035806d1d5a071c0378ee51dfe01843c292930e4a173c19e8edb009207bc36545cf80d601b475681c70046005c0a1819b03d60ea4199886687eb083c1fa84410896161c036906d02de42da1fac01107ea083a2e5d2f505f915fe85384452149148e857844521610fde28883f68a33399435943f79d4e10821fac007004e008c00b83f50a2210942108149028a19842c48e6287eb01b41fa844510bd0fd62c3906b02de42c21a5c33b0d65083e05b891684171fe43ad91b4802300440358e9100da3ebc0b78fd283ef169c28341f58b0e38da008c01103ea38dc22288ea83eb0044222806d0b0e2382008c01103ea14b41bc41f5802202dc28a806b00de3a140368e7d19ee3a2c23185230a4a07d42af85830b0e16247408e95038e03bc44684a703ee39743598e7f00fe04243cc86c91d1a0d2472c41f580d601bc742806d1cfa3a2c06780611036246c71b8e95111a129c22181f707ea0fdc1a587ad1d321d5490c81f50b9e10b434588010e2205dc13b8e8904e23a0c10581ef118209041e583490f723a32105c81b00c20f241bd838105f6225443c820b041e054228bc5b51d0507d640d81f512290fde03580ef1d010fd6036806b1cfa071c74041f580d63a2c0fb806f1d0a01b473e8cf708c601841a583f51d320c4c6c54011920201ac0378e8500da39f474580d31d02071c2c38e9511ee22342538443087a03bc34d80110862145c28c81f503ee0fdc03e808300fe39cc7498e7f0a8e1c6a0fbc06b00de3a1416882771d1107d60358e8b0d3601bc74281ef03ee07d474187d30fee16d42d6868b12490fde0e3870883eb07dc0fa86d4802301ac0378e8500da39f40308819120a0d2c2bf82dd069a4a4c364928d0022042c086843b0b9e172c48f43f5a5264a3421d801107ee0fd43648351123d0d2e2e682df25264a3421d801107ee0fd436483510696247e34586d50fed15fe3b38906816f034c060806b0af205d448f80b709b63a5205bc579123e05d406980c100d602dc26d8f14816f05d448f80b70afe0de406980c100d6136c76e8d4f1e1e10fc6b44f1b887e3c3a2bfc0d3018201ac48f817509b63c0205bc91f02ea02dc2bf87cb0e1e05da05bc91f01a6030426d80b69d6b165c2dc4ea78046005c0a48145102f199473147758eea200205bc06b02ea3c041bc8d4f1e1e0fbc024843f1e3a205c05b82771df102de036806b1d62071c0378ee903de03b405b8d06902f01ac03e807f1cf63b040f281ad102d341e16880610f5a48640a88240816f01bc0358ee905a201b475880cf00c2008c05b842f09560bdc78d873b0d8e0424760854722c5247e0ba837900da247c6a78d0708823a9c71b816f20d53a9e1bc8d4f01a6030426d90b09a0f034c0608d0709b642da683c0d3018201b426d816f20d924ee725873a8bd31d6c19a45e58bd2192c2f2491f82ea38dc475c06d11c339b47eb48c5a0b205bc85147a38882446a205c027002e1e8a0bac37900d605d42058eff22b623146a79002918b05d4035840b1dfe01b40b6905a916343bc15390fc9107220c83e81a11ec1220e0d1819d1ead212631e86390a35102e205844b02ea0de403688491a9e217e834816f215d21260ba840b00da20740b8883182de3eba40ec06d205e05b47e944c589d6156468344c18cd21ad2205c17500d63b3c1bc817500d601b4756840b1e2e11247868d4f02d63a42205c5ed06f205d4035853900da3ab468c84c3097a238449d88eb0d2215640b581e503d21fe47488849118a1d6c288813f073a220c0f0885f066a0ac435983df1ded078605284a082eb0de429c8ea710623a9c22184c311d610f422284c1098a)))) (q (q (ReplayFast.packedGroup 6 0x9601280d10542008c06791eb248e01b4035846f08be042437a80270d3e034c9c086f7095602dc037861f05a215dc28a81cb00f229643e683c6823f075408f46d3873e37ba315c5cd0c551b0e03f808116951a662e685eb12551a5632c85e6876f0a941db462b94561b4a314c4bb0b9f076c2b9454583e6385a291c3a703ce3f4226ac0590295132e2168cdb0c2631ba216c60f0c1a31a2215c6770cda19cc675440b888a21321b8cc45119e310208fc11f0a8908660f782dd048108060798998830301348bb414d83aa0532072c0e5095206020fac65d07f606c62cf803482eb19a48f886b4821b0804395410b896e151c2b94107873e393a082c1f904a5030631480d90c5501860f7824104321cc439d401580a245e2002c5cd0f3d0006036806b002a1fbc00280011d3a034c06084db088a01b48184001800205c403041038aba0702030c06b002a01b40028e371d6205d448b40178346217a002c58700da005403581f51d62219c23787ef0216001408688d10d36000413b8ea501e201bc75082d1094e033c01185890d66040c00b8e0507460e7c0c8882507123a7474d8529069206740e287a1086220ea00bc01503ea1fbc0858005021a01b4035846f1d62110c43388d10d36000413b8ea500de3a841388e9f03de16243598103008a03c416884a700c2009c00b81051cea0abc432810710ae350c294847b084a160c2d186ed0e66085a082c103018201b40358061002e06c40558e9b092204147578e9d07e60714918410381a201b40358025010201f475181031ce9041e1688431085619b417b868b0e761fdc36387b5020e14720fac7ef002a01b40008123088a39b4818410b80da173c220844520d500563f78015021611040fa83710a450fc62ac8512821700043f78867002a05ac08585870e35042e1f8810b0a6d0fc6035869b081610fc766410b8246034c06083790a7213ac289855909aa1c6a00ac37110ce0fc400087ef002a042a206c4e309fd042e06980c100de01ac030816d1d8a3b4c20682771cf23b1c01f8d830b0e135423d810a87e3005443387ef00020dc40b6842d01a6030403583f10a523d6a1f8c16d085a0fc403585370b0e3b4a216c4cb000a01ac0138017084a108434c842d0b2e390c37c86950a691a6634c85390b1a3b4a265c06b08e910b6037806b081610b42e38ec4885b23d4097812d1085102e0358ed487e314bc1bc437182d6000215dc6df0d690056000816b002904ce3a284ca82070aec14d40158fde1114000810310ce048c0358371002a1cf473c869b04ee14dc29c8ec709fa03c40998491098a3b4404183f3110e1fbc222806b00de3b1416888670e7a1a6c0008103008a102a099c06b00de3b1416880c1004e005c21180ab0152168c2da82a303363b0c02281ef042e1cbc39a8733247a0fc43a8824102660bec1a4832d07920e2200ac3710fde219c000810d088a0014060806b002e11d473c8015015602a41d1880c802b1114035873d002a0114443401580d6111473c84911da20fcc0378ec50e7a1a6c25e8103085a465c29a85150029190e39d8240885b020c035806f1d8a09dc76382d1081701ac0378ec500c218042e082710c863b0a1b8c0010fde219c01f844500d60dc423d873d04ee3b1c222873d00d601bc76280e500c2042e085888686e3009c00087ef10ce00fc08180170846168c03e844500de01ac762873d0b6a09dc7618ec703de0b4415782170e5e48f4361842d05ed042e0f782d10b06042c376815506e10056253810301a6034403580611da21cf404183f308163b0c02281ef002a1e546c4843b266a3b5a321c1ef0c8522362c3853b0add207613b881c910f09c476148798cc23812433c0010246234a206c0d30182103242fc2af01212136426844b089a4522426d13b089e44f240ec2690b711fbe00087ef109a048c40e484d800205c43f741758af205d240dc4fd0a6520662a7849c8363033c01181b1032120362c486b29017068c0708092821b009c00b855302191fbe035806d1d5a00040b58ece8fa716dc3bac6570a251146345877508a11ee629c85370f33156427585128e3701ac7668ed3087a3b3a37cc06f0d06179a2e7c06d00d63aac21e8eb08b93110c78d4583855e025228dc5970b6d14661ef880c886707bc12043f7851a454a1fac27100823a0a1a5ce570896392219dc023002e0e7c1d18142863f07cc384420f85ae49ba0d9c80b184504362aa842082170b440f782af0302025421786ed24a20bda05bc06b0a321b32008c66f243a46d2002c027002e198c33084248003083c2c38011041e0fd405b810b0b061624086843d00d6009c00b8005000205f41fb8efc800b01bc0358027002e187c1fb8ee28003129c0698027002e06cc0008005067614442108ea7270a146403c92d5063d0cee28d806d00d6018401180170da23c447558ecd0d661a6c0e380ef067610cc0a182d71c7e4a4c1a483708367034403580250366116c150869b0696188a0d9c51b03661acc34d834b0865146e01180170cca146a219c0d100d6008c00b8025067639940a1851107460a6c77741b380d634940d98f1086970d2c13b831e869707cc04084a701a6033c036806b004e008c078834b08de4e1437b91eb25620fcc683434b886619941a5443383e60b5c040806d00d6008c00b81490286) (ReplayFast.packedGroup 6 0x26604c81bc994719ac651524b94e60ec454552499572130c558524787460294922c22b0591490e13b85e6a4831a0c2f1523f963a055c5fa52358cd219b465452338cd219bc5b55231818a030c1e2522f8be2339a28ec6730a3948a6877868aa4371afc67d5217a3ee0cfa907c3ab0799483612d836ea4170e0c1f252019ec61ada1fec3fd19d547fe0638576899f134426780daa0e71a0c32e81b18b3a06c2598c59f166114763da915f09ce147435c814f20e547f620885128c4b189428e4b2fa5c62cbc40851f7843e08b401a51f189ea167474e51ef89ea355a608c6111821299e30a860d14cd332e07892c494c3298466541038142040a48bc91719ad47a618a812f066534ce69986b89be70e1c6f94ef19de218443068a62a3cf1b7c8dc833094f719cc33a8a7aa3c3102420651dba37a34fe69f8332a3b31d6c38651cf803a00bc0a451cd8246141a6dac12f1b6947060dd81bd00a605228ddc3151b7146de0978e4ea367031c2ba44d981ae136229fc7bb0a7d46b609d82390689464e3ae9192a3531a7433f8532a34b015c0df51998bfe380a55bc12f156d463e25b8472a31b04bc6d64b318496179a50dc1e907a1284650886170c1e287a508cb310c22286a504ca091421461e00e80330841354e33085971aa5460e647861114a146062ae801f0142106c6ce517f8b9a38c28b8c4b70ae943be334866f0cd62d8283ec59b044216f2837c4b70dfd41b62f385e1049e18ba66eccdd07c941a60438085037d081e2cd82069b3b367424f50138cd237427eaccef0c2229ba7b5c2570d39382e705860f0c2229227b0ccc10c22295a534cced0c2229b2523ca4714d13d6e3088a209e37137c31e8f1a9eaf33ac1d58f6a9e37473c2894f138c22297277cc5fd0d3937ce2fe8df29def0fe423b4ef199b618545334da99b520cd24f9c7f90eb627cc77886151deb373450f4ef19b9a2d5a777c1e5034d3ba616f8708946f185451b4ee387564b8a36cc12b03c61b6276ec6850b3e197276dc05301ea029a75ec5591d793b468bc82869d7b028420c84a09d570c546e84ea7a3861a3a751c05b08453a862cd82210b71241e3478209120d3a7e334866b18d93a76341865c9d333a0c56f4e8581da34da596c60f16593a0e34281f49d03017402c85129cf746546114e798d62128273ac55d23c139963088a0c9cc7187433886b49cbb04bc5564a559446055c52a4e598c8219142f04e4f9b6a141a3a0c7410f2532ee21885f30d1e1ffc3a685d0990f0c5433c86d491a3164c30e88d0949f16fc2dc841b197529365268a4f0c2a321a527c611149b29343068a4e9c371a141b74c718c1a31c24f9c9510c2a27ca6f7cdef22b131c630a8950929f1834308894e98cf02340d54ab79b6a38ca530c61114b5292e1bf869c86630c5419843ff87fe386a523c60f0c22292a504c6110c1e2822522ca4514c218543098a4694c3298430b8c6694d329a430b8c70948b183c3068611148928465088617156d39260988aac98a7183c3068c5298c30be41614aad9b6e2ab236cc3ab0db1317e62f8ccb0c26318262fc60f0c1a317a200c4010b41390e32585b69c7f47342824e378d06178270bce1715c2184c55b49bd8c1a183c4de4e178c1e183455a4d818c3a36021fec3fd1029381e11582c29bdf0c549614db18962136a6d5c2fd06660c54581489f8736227a583c6910ff21d6c17e8333062a2c1a3b3c9130ecd36a68ec86909b3f17d44db4d9da70212c42504d6d83ca269226ec57d09ba1a2a557c1e31ad924064808aae965f19a45974d8b8736239a6c1cc490c1a310a44ac89519d935b61d58d7c9ad300bc01882a101b24e025f4c0d501ae2fa26a1c179169534ee018801f029132ce30e8cb29a4f18346704cf78cd233da683c65f1ad933fe983868e99ef04bc8f44ceb8cea0eac35b4c4588024e0248fc5930cd6247a620c3a9184646ac3f44c0585fa47646114be9854200cc9c0419383a2045c0c94aad8d1e28ae3fc89998eb6169c3cb46d98db246d24c3c5ff10cd146e2fc851a92831a6c764485f8612217a492c67d0bc1246e30e8c46922f187466849158c3a3232489c61d15d1241e2f487f8920b13dc32e44ff89c62c8c8d684fe9203183455648fb8c1a2fa247bc60d18091f1e3dd87c691eb04b48f448eb8c821aca36dc6db0a0d239e32f8d2691c3137434848d3969646dc57648d188621742467c5930c3a182a466c3a9174d23261d48bc2918310248c9489f86120b2a44dc5fb0b7122563068cde91270174250420b84164562447c2370b79221e11585bc90d300044344867845616fa432c22b0b71217e11582ca90af202c60f48438c1a3272412c1e7184920363ee89fe9017183460947ef86160b2a3eec60d13e91f363068ccc8f3f1834644479b95d218745784797a39a14023c6c7fb0e3d1cf6571860d15d5000e16980028e6b19d469d4733845a1f72059c0670165005e07680168e5f03c4180435b81d60d6a22ac0e308a9102e25e840a8b0701042c145c9888e1722395c6631c0d17be2f788e6876b00fc1da471b89561e6a37cc2db0f2d042e0ea810a8ddb00fc40541e18aba078236fc3ab237d1a6608b8986832f0e0467f40d381be1e3205bc07f010636ac6d480811b3e4c246ce93151b6219443248698804f1a7c0cb8031245a035c9c081d300f1)) (q (ReplayFast.packedGroup 6 0x10e616a923a8177179405d81c7166a1ea4397875708721d1452a84cd0886411a21cc5e51f5e10e40d189fc8f53071c05c903b0f523eca59ac1c7017240f47db87a983461ea252ac5cd03ba27f2524c5e5149234dc1688b3514aa071c7a38f4b1e92110c2e68c469a6f3c9c0b58f3e94ab295425384af1f412cd67a2816b1e65295652a8f3902d63d2252ac5c7125610dc69b84431ed129267a08f7d1efe3e0c7c08f6d038e129c22185c305be10da154c1f1054a0aa240cca55011e2cd40ab8c5a8e133fcc2408ff0894b264c00a4455806600c422a41ed802a03cc2889379002a03e40fd80c3018a4dcc0f6445586560fea0f6c051002a03ec07980f90d7e154c29485090a2211541f586a503f6030c06280bf00d6198c25283f903da0f1c03781211d061faa0f6c553002a03ec07980f90d7e14a4284851100a21154252807d07d60e6c0fd80c3018a02fc03588190e2a04340f68709209a408c82d906320be41040e284a722fd1c2603e81c702d63fd4803900320163f9c6bd84a70b9a1c2240cc3f900fa0f1c03781212546092440c8065038e05ac7fa8fef200e400c80582a7094e332a40cc07d10323ecc7d78fa91f4a3e9c7db8069094e07141538cca9033068c01f904d209602cc82044a58a9247fa22ac6bf07d60e6c35281fb2596030c06283c9245a06442a3802f006204741e388190536108c6a9874b26f201f422a8065038e05ac7fa8fef200e401480582a7094a332a22aca490346413482e904b20c6182422a4a499f663ec47d48fa709020a9c52453799e864dde0b58f2ca413020416782a52411269e4f481e9134d4dd62cb85f90b71074608b81d0a6e301340a4536f82ce0594061936d803645e221bcb15086e003600680130e114dae9b58c0f03ca26ba9b5c1e903c627ba313c6110c4d4da61fc918e8af712a42bd489b8b2e226a9b3c06500ce0d629b2c30d04f94d8e087816483af075c0b35361a342477a483c9070b7d4d7e02e823a908b0e14117935f067e1aac42285b8a6bf19642dc535d825a141a9adc59d0bcd44de09f8d488f171e2c35c4d578cca355a7ccd137220e3e6438a82a721ed4d661dd81faa6a70e649a95357873208bc9a9535586ea474a9a9c375105d4d4602e92a2a69b17342e291229b1f19d46c791be899303c42644d7980c635e294bc0fb00d6076c94b443589560fcc21a534b82e205bc7d45349873a198c4a44dbf9b7e0bf29a3c66d0b954d0e3398d8f25c54d068d081a6a67f3d8c945423f847e174a99ed1150b9a443a99dc6890a6d4ce618a92fa87230c5c1c853378882450a999c16b079d4cc60b6816b1da94cbe32c864b06dd4cb618b86d4a6573b842e68efea653153435953278eea16f2929c2050541217e1cd885e802f00fc00b472f85aa1cba8d6c0a524a5160e1d091ac876b038c2c1428f81c20ed20a8c06502a1090e0e48242817b0a3c05e52878b9a362494382449b6b38cc18b8db4a64b016c8c88144a647078c97b531f84563ad298bc04d22f14c4611382ca9a530e7c694530f82620bf2985c39f0d654c1e02d8420a60b477c981d1a105f92df65be868ca6030c5c97dc12b1ba14bde271812d0a0246bc8ef4d3f9a7e4a2a97acced0c1e31ca182c2cb05920c1415052f3810e4bc604281bca5df0214045849ea5db021c0458548a5d705741b752e9882e16da96fc68504a2179a96ec0f301554b662cc84150b6d000e07180029d4b05c40b58ea4a5af09741b952d58cb2192c1b652cf86de0db412683c2a59b177c32e52cb873a289a963c6850bcd034620e80d0a58b2f1c0e981bca583166c11185b8a57f07040de81111ae14aee02d8148a5230ca48b14ca3a52230a2072c4f50805033e0439163019e00d2021c04301c910ae2158ca2989708e462552b1874207040de81352561355e1908d56a573236c76490711d154ade96a86cc995710c465552b5882e128207fc0ff0ac6036a959c41509de144a482c68312094ac60438034a1db1aac0e04ddba1da376c86252a381164a8a50ac3ab07522852957c4b30ae94ab61d38a88a55719342f352a98d664bec0de44d9818613620e8c1d102c54a9e02e85b6804b00940de81c1010e0a54088922700b601e4951c3f9006911de23b859907f216f294fc2ed05414a769c2807883f3144c294864d0cb613c48ab81f925370dbc1b5929983ae058a8ffc0c323fd312e1d08c4aa2e345c42a4418b831606ea67ec67519f94a465ea83a716d94a2e1d483ce8f4b1e941b4457f8afe3b220c7c55109f6063c8b5d18f0a91312e8b59277251530be625860f185d49d6342806f0cb9499e9339274a51f0b942f1528b826a0d0257bc3a915ed4a261b7928382361972940c0c501860f0a93fc443089e3bfa93ec5b90cb216642cd834524f304d401a527786460c9401a40d18742105493b406f864e49e2036c06f01a201b293cc32900690aee33482baa4ef04fc5ca527383d249ca93acb8107622c82939c4c30b012e566ff8345064600d2375c6eb172949be09f834689ef1a1c27b83290cb949b627391d4a4d702946ec4afd87520eac57e526996e20ec4588526787560ea45855263831a1522930cc4f098631d292ec7651021341e2ab8d06a4b3044c08a865ca4ab0ca41b552538aba127a927c317062a2c026e4cdc91845493608881bc80db01b406783c306d1) (q (ReplayFast.packedGroup 6 0x24a649189bb10c518ce06580cd0c6600ac12989490b8e24a24ddc0850112373a34ac64f0d2926e679285a91e6126c62a585489253032c0668631019600ac129808b1dce02244d88eeb0b8624a24d8cedf0c123baa4b8c511084924de042808910c60e6c6d24927926e183449349499e32171477247758ab2105c3ba8cf491af00c427c828f15f1223e20e888e919b0b2407a80a8914f166c1118cf4907b0ea4900928a824f0c6c09383328fab34943ea8e68907708f413e48318bd61802417c65f0cc614d23eac4451cb516b63ea88d70c7616b240cce530bc51f96337921d066110e624780f708711ea60f7873785a20bda397cd2504e2343a213c491084d1cb624a8aa48e53094c13e47278cde2df2392c9d1025e25a2384c68506e51bce1d39153079a0a2463046f18cc60e8c4a446efa4b200d2372c12310b91b7600e87e4815f014c057462b8d02292a312c06300ca01a475645d781d6039c84e45198cc61a7c99445178ce61894971404b80964b72238d29d07f201e21c7c4e1234d054e1d8831d071d04ce238813302a5131e2ad8512897f0ddc41744718346054a231d10f0b8e435221bc5c7086d0fd63418b3126b600d21b3cc1d16f60ec458d433d895e18aa17dc0df00e90ace17782a0851718f428f41eb9ec637ea0c2cbf7119a32a20c1cf331fa6067c7e141539eba06747a94133834241e207fc7370de103861cc833d07d500fe288803e817300bc0a14097a4b2050a049c1090309023e1ce81bc807f025c07080b9011e00fc2bc83c902d603fc294807d0cc6161c04981d1030e04cc0e281eb0e4e4af445341339d7e3ae47608069094e0d7c1b08ebb1d6e072416e92048127038435f83c90af23ac42378ead2572129c04981c9038a3aa474d83d302a63abc24086ed02661bca0a9d165096e151c2384093807e03840f5872724724af4049847b09023abc25b84710a76151c3778e9a81ff05c404bc0e1017214a404783c90af2161c29784c7012e00e40a981eb0e4e4af4049803902a603841e4857903d61c9c95e80910dba061c07f84bf06f6401a0a9c1c5038e0d9c0e882b31f6503fe151847b00c6038403e83c90af207ac393872524721e1416686dd03a24c641b3802f0202060c14d818505161c2429d8ef6812f198c2a980e10172023c29485870a5e131c231808d259601f41e485791d2a3a4403484a708863a5c04b8e7d038e054c0f5883b107a1c9495c8785059a0fd423d84811d2612dc238851901fd025e74a8e9108863a5c253806901c201f41e481d126320d9c017801b006204040e281eb0e4e1c9491c92bd0f0a060c17d8097012211ec020851708450bee16682a305160bea0a9c0e10172023c29485870a5e131c2bc83c901c2071c0f587272472053c74a8e9108863a5c0a992b907ea11ec2408e93096e11c429d8547030a0d9a1fac727257a0fd404944c7811a4b2c1e48579136226e42eb8e95098e39f495c815706f625c2263ce91094e03840e893191cfe04040e281eb0e4e1cb491c8745030a131c29d847b09023bdc74945d781c215e401c85d7039247944dd45d783d61b9439444618b6a4d7a21cc4b109ad023e2c3808e87bb072481241ed804e117a0eec60d1891023e07080b90aa6198c294852f0a22023c0d184630d7e067c0cd80e100fa1acc7028cfb03da0d9c0ea81d1245a14ec2a381dd08721b741ee83d31d223a547498e891d1a01a425383f309020b4c23042b3888a3eba0f6c1a3033e2acc5c68a4108720bf41ee875924ca2d2c15381ec811f038405c81a30d7e154c28884630a1214a433182b30d6638142eb81a308c6066c04681d503a248b40c88547003600c408e849d0846023c3978e911d2a39f474988190902354c62d843118d91cbe0d186dd9cda1114418408f9486023c61845d78346067c070808d00fa3f0c7e38e7f1f7e0d9c253803907ba0f4c7de86dd05a607246bc43679f863f1c2228e7e856719a407080b903461afc2a9851108c6198c34787f90eb6381467d84a505660d9a252ca1305fa28b221cd2b903a23efa1b3c08f0c2a1844570841715710bee14d8e86851f07540c841ed9f7a074405d418783b2059a05dd34b1d4a3a2205cc6bf0792154c2bc8663002a030c07d80f301f214a42848511017607449b7816306920dec194802f02020fac0fd86a507320e6c1b383630e2a47fc944853b0a92061c13f85af080217042eb84a5087202e40f69085059e0a3a05cc1c5210a071405c828f854e0bec3a8874f24a24af4107828f1f7510e66bb872f087207147a9472f810201fc7a7443988723dd47d08f9b094e1e8221cc72f0f423dc403484388e5f12a42578f96894b12947a88f7d1f063db403f81c5095e0b7c3d044a5a10e07140f6c19f03d6061491c8726830f16cc9af40bb802a03ec0798511259603e41e4857903da098c13d826f094a179452480bb030e1cbc0e3905320a2413c81f85c70886311a397c07d0e5e3fe47ed8ffb1fca3fdc25381ef0b8e3ba2397c1a302d607ac829904f206a40fc39485c724a235ba0c3d05502d63ff205dc0bb0e5e019c16887a914aa061c80d4a55834605ac3d8903c830f407c7f184a7030d1ea6033807d0f520b440338a55034605ac3d8903894ab3f7c80b84a9030d1cbe3978a551fd205ac8214a5580fa01a43d4c4af08711cbe824816b1fd9) (ReplayFast.packedGroup 6 0x128c39f802f0c5a170410787848f0f008c01481c301ba086406d84b51e6d0d86011802903860d842eec0dd04321e1c06d43619e76003c79383610b9a3cca1b0c1171e4207340078f2702d200bc1508f29063e046e2578f32801f0d84799811b023200bc12981171e4205a400785dd04321e1e2598f368f0b0a8479445dd80161e14739400f9a5634b408d8119005e094c2ee8f3b004600a40e180db0f0e39cc00780fb1e6d1e1e01480230386036c06e811b023200bc12981171e4205a43c2cd2b1a5a177479d84af0b8201fc0e181670d0619742ec8f39088e2b8461045db8bb63c8a1b1cf3701f60b5e791816f1ce505a616b81691e760b541b1416989760b5c1668023005200bc0e180db05423ca4316816916c117762ee92cc85af3c9c16b8f29059a1d0601782a0859f1734167473189520b8494945f78b8e09ec79c45df87964822264d2190a89070e0e18f32843303bc79141c38386177a10bc43d0fe5070e10b8f37094e1324793806703863c8c07781db03aa3cbc79082dd069a01fc949925102de39cc2648f27018635fc10c4217842e3cac2fb87871ce5085e06184c91e4e0b443a08f390bee39cc06a829122f235fc4dc801d006e3c940f7878505ee1cec398821705460a9414d8f288f0b171c799421984323c923a0c5f714d639ca2fbc1d91e3e05bc79144c99e4617dc264448d891a1362373c0ed1e450c0616a83008bef05bc2efc1d91e3d176e0b784c9801639ca1b1cf2b04ba3cb219ec0eb1af1091e79883ef0bed003e12f82671e56132479c400b84c63cb2004c1cf00ca0d3400492930d924944007824680130024005887e81e303c416682f105da3c9c794833d1e4a083c8c2874085b70b3417282e71e4e3cbc0f9834d059f091c9108e2082d30204799806901ba031c06180c5017e05a473980fb167a3cdc7918f2b094e0b3c1528b19240d05a679985db1e72037401d844700ea1b8437381690eaa3cac167874082d303f479b8b791e4603f479b80dd018600ec2e080811a5a34ac799835b0a2a1e1416c82db1e5e3cec2ee85df02d205bc78f416986c605a408c92828f0b018c0b787851e3e07140e48f211e5e0d8c6a64b79894e3cca5b0cf2d04ae3c925a2c6271e492cf603580f901b52cd60e482d30f092c6e1fd8d5a9633070c0e381c51e3e3c84293811702c52c060ec81628f2729542e68793243235ba57bc0eb00e91f9e795878784ea3cb2266c0f109991d162e382f68e830a9417f436186c23cb22fbc5c31e6226e421f8d510e8217da18fc081063d0cf63a280f105be111419e47578956129c79a8f3701164a5a3a2ce730c4f09bc79644c985aa03c426482ff0b86129c3a287e70c4d1d1616a80f109920bfc2e184430f0e18542fb44c98886129c3a88757251a1d146a884c907da0fcc23d918f1e692b860e187ce954b00147994a6b84f63cb252ac5cd07de12bc21d4a4b867e474c02c81449477251430a8834826704cc6eb48c9919230521b3c36717960e9c5b04a2f96b6305c1d38bc4944b289458c83b116f128961d583a91605288e1b383ab07522c1250bca15142e28941d88a3a942b285451183a7145d0a4e0788292949304141434a43a4ce328a505cb1707622dda4a6c06f1a052516505894d025e2512505c12b025a282a213c0570cc2198c213414b80b6052a213c3f9084d29064e5812f12c526ee097812d12d525262718bcf0a7924d61d483ab16010a762b9829d01b524be07d9316925b0eac57b4929967a2e8c1d38bee91bf2ea45a283a717f1236e222843d1e21232e00e8033084922f60f391de917313ac74e4877827e21da0b0c92302c2218a440c2510509058646f81610bda17cc98f892c90ef0e842ad906890d708bc44d482989c604b42804457a2b246ac8a94089810a022453543e190ee20a4435888108ae022c042808707c222e483f81a31eb122e60458085010e0f847e241eb8ab2105c977414983d61b7a010c871004202140168029003200ac0a281490aa24ac244ec08b010a127214ec69f019a03240458087053920e635486ab25e5118e04280890d560b220b0c161010a0224535886282c3118c0b0893e905b42840b79056877b05b47ff4161819200a445c8161105a24dc0658019077a22740a188390116021403d808711963c847e28fc11f863ee406f803905b2072422384ab1af1227601480850032021c44e48b98bda001c06680c90116021c31586a90d760a72416c08500520064043882d113b06dc44e814891630c5c69f484d8bda111c426482d905a20e644e8838905b0064014814301160214043882d03060f842f688b9088e22f406580850056078c7918fcf01be00e41bf89350b82171c1298fc8905b006401481430bda22e4458882c917303240149095070e058446d48b18196032401488b102c20ef445c48b181120dfc4588fef071a3ffa45cc8cb071a22e2465c0891f9605bc7d348b99fa205bc7d648b1819603241e1489d819a0324438852f0a5615ba231c92908c617b444e9095127d227649184630bda24fc06580bf010a022431586ab248a0c42231c9230bda118c2cb886510c518ce06580bf0621118e491892908c618cc4964463810a02242f6886310be219411582750c960b24355869d019603241de802b04a6227446588b9125e0e9c231488391623e1a0c1c8830305)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa425045dd87324d4c02c93548bb7078c70a4571874606ea2b7c69102e61c4440045458b3a1782266c669198913269a9928089470e7c6844467873e089c25f437587320c849a9837525ca0f8a21bc3f927010f06018801f02850ede096812f12bd0e361c6812d025e259a1c6c9cf02562b221b8c363138a04ac55f4363825a04bc4ae434d940204ac577431fa0be401c0b68f0086031ac41f242f583aa458a177c6bf073a0f92176d2d307810bae07e917285b704c416bd1dd0a0d0aa61cf8325026a342214bc6652615091e8f983c2848b0e845b34243851a054a120c1db0ae908ce11981410689086607b80a6841f1964325836a836b1ac46ef83470226014c0da80a90ab205120e1c22b113506260a392b882d3124477b411b873a0f9a08bc6a921d903c61cc935480170dc42f78c4c8013002478f800b05ad003e0078e0509b5004e2228af680171f9c0058f3701f629ac79c81611e4601ac0e18f33002603c479d84b501b60bcc17782f51e4e3ca4797820f24a21d441db8b4481e33ccc0058f3714d63ce43138291048d004e07d8a6b1e72058403581c30b8e170c7938f3b05e64b42005c00b0026002478f40b185a2129c22185c7099a1e9c94692510fd9004e16886e714d63ce479181c71e66129c22184368013002498c400f89ae155426d400d85d2243a004c0311e66004c7908009094612ac14b400980120bac08b82a91e4e3ccc0078f1f02d23c8c0e3816f001a39cc2fb93768013045c1548f271e66003c78f8169031202c41208f3b0b9a002479782e705da3cac79480f1041e3cdc3a187951b12295479a85711e6102c606c811705523c9c799800f1e3e040405882190dce3cdc795811b05d20b8c0ac8f3b1e521c2c2e684c88483045c1548f27001e3c7c0b4810105ea0bbc7978f29039e0d345c44189822e0aa479380131e42003c78f81690202151c79a80830312090479d82f51e5e073c9c742418312004c79085471e6a14ec08b82a91e4e3ccc0078f1f02d2173400484671e5e18241768f288313036408b800f1e3e040405882190dce3cdc795811b05d20b8c0ac8f3b1e521c147258240822f0aa47938f330386145408b82190dce0bac79b8f2b01b2161c08d82e905c615bc79d8f290b9a151449d8240822f003c78f8189001e3c7c0ab8243048a3cec08b84bb266a05a415487a11e4d09161548f271e6605a42e687a100263c8401880831e6a12dc122424380263c8401880d90486020c14bcf35048b151c9c0424385523c9c0078f1f00ca05a4949925104863cec17787391e51090e79981690b9a0912120c0131e423ccc29d85470e363cd20c4c1c71e45045e01780810f09003658a800d0875004e0c48f2f00263cac08b800f1e663c7c120875705ad09060c48f2f00263cac08b81c326e601fc1548f27001e3c7c0e580131e561b9c12085c102d21e820c4c0131e560aa4793800f1e3e0d340c4401380263cec0078f1f0052070c1748243167a0b5a121c0130e7d09060098f3b0976070c0098f3b1e56045c01480230e96036a0c4c1170dce00bc0c482430f090626799800f1e3e008c01481c3052d045e37380131e760aa4793800f1e3e072c7998169020200c406c82f505de3cbc794834d071a045c43f824280270aa4793800f1e3e072c79981690b9a12bc00981891e561b9c180834d04823cba0c4c01301b23ccc1548f270b9a003c78f81cb0202070c17182e71e523cbc16d838d069a145437c83010e76086491c8f37111a0622009c2eb1e6612bc1548f270b9a003c78f81cb00fe01940b487ad1c4648643ca8301000a004c0ab843a86033ccc257800f1e3e072c0b4807f05523c9c2e687a085d7008c01481c30bb90aa600785db1e3d090e0078f1f00fe01941c682431e450a5e25184a706c6036a120c2e705da3cac79486e7063d002e0058f268237003c78f80230052070c3fe80fd1e5e394c1a68f26822f1c5c92881f300cf0d34120400f9e66003c08d8f3b05e63c9c03382ef1e5207cc0b482e91e560bdc2e38f3905ea3cbc39c8f2d0692045c790838d0dce09c479282c5054a28541544067801e046c79d82f31e4e019c08b8f2105ea3cbc1778f29071a0ba479586e70e32036403f8169020200c439d9251247221fc949411b852e1cec007811b1e560b9479382e31e5207cc5524297822e3c84007811b1e560b9c79782e31e520e341728f2703e61c6406c8169020200c49389239052e062430487f282373ccc08d8f2705d639cc03181171e42003c1788f2f0dce1c6403f8169095e1eb43aa830107963c8a180c6e706010bae08b8f21001e046c79382f11e5e0bac794838d1e5e3c8c1e586e705520964792411b82361b9c38c81171e4201fc0b481c31e6617343d083490f9d1c6608b8f21038a3c8a007c00f1e650d8629d9380801f1d4c79d80290046070c38c80db01ba0d84797800f1e4e045c79081690b9a12bc79181c50e811d4e38c862e8e8301fc3d083490fb11c6679984b31e6e003c79387411e521c6439fc4bb1e751c660f9801b000a17343a187950e320fcc25b8f348e33031c3c891791ce50d861b084bb0e7e1c641b08787022e3c840078f27005e1d4c2e08f330f0a07340b4810100620e3418f887f831212ac3f9c53b27023cd23a9c62d06c11cfe1b081171e42073403f8169001e3c9c03387870ea6) (ReplayFast.packedGroup 6 0x7947e84867873e0e6c2d88a7315560e8c0098735069d1d3e1c4812d1ffd16c61cd839f0746004c1a785b107360e7c1d18013069e0c5c3a78b2112de2c442968131162e07943c3ce670af91d469818b668e9f0e7c1d1801307360d3c1d1839b184e0c5c1d891bf101e1d6c3fe83328c4b23dc60445b18b6225bc7248b108b6319bc34785cb0fee26bc8af8dc0869f149c1a78b8315ea19d45b88a8b130a04c418a814725f646d45c0875f0a5a2dbc5bb81e50c4a3f3c34d8fd8869f0efc1a785b1152e255c5488a8d14e20eac0f386e3828e04b47e845b1877e051c29285b107121a6c3718b0d177a2e3c9b586eba36a3f64312875e8dc7149430c8fd107562c22312c7110ef605dc22785808c3307a40f1898e8b630efc7e78fff26d607a449a434f877e14b41c4834f14e22bec585857f8a4a2ab21a7c34f152e255c5578a94869f051c18a85251f563ffc1a783ab1a9a2f52292c12b025e262a247c3a7063a26e436f440f9a4e33ba19dcb590c1a2d8a009c52b00250bee5e3930906d1004e1d1852900260e7c1cd89eb0c1a1f3417d82ff98262f046988ce085f7232467142cf9ffe42840b5905680eb098498482c48027289400984170d620e8c295841509e61abc35285290ad6149403a865d1312463c6cc4075882e165c03a42cd8c3a0aea03ac39b07460e7c97a8e9f0d1e20043bd807518c64dac2be40758d1e1fdc8af86b905761bac1d48a9926022672033c2d103de2c6403340138a4a1ac41d1852b09e6144c294852710ce1e1c27e8a250a2a01d42b4856b002501d61d1839f0d5e1a94447809680270e8c0a685ed073e0f041cd833b0b460a8c32c85970b62463c6a9801306924b3c13b826501820dcc1d292810786359c26d82cd081e123c17d82cf216a430485d843d00e90b3e17f908d20ee424484d902903de0b3a17fc2ff0ea21d3c38386190c0a41d47109026891f3b347618ed71d9e1e4c762440fa6d606cc41240138c4a0e8c1cf83c1231e05341cd833b0b461ac415183890182356c13e9309058a123c009840f1d723c047798f0500fe0714254440f81ce231403a8441112d01d601e840f0dc601d2009d0a3214a3b2484790a70afe0fbc02480129ab70c0c185829c9aa71ac4497830d09412896512839f074614ac30789eb95d633b44ff8bcd19de19a498049a9935230240f189ea904b33544128a00999f266c0f489b2944b183c1cf8aeb0746183c5e68c49191e28944ff4c15833a4a2a5e1c40505b52b961d491e4945f27d45718c891c92337a512c40705b527de5128a2e87230ea41c848c993ee23240958ae491932f0c60a8ccf11922b9418b91da9aa3193c32386550cb6494a2f1cd9f13e90ace32c864f0caa196c10293090566178a6a6cdd1152d34fe14785489a6f107426545d38ce2174a698c1e9158d34b61688d5c80cf0b740334d2b8ce61ad246dc44311b522e633188b891af11b446b4d098cae4aaa001c1cd0005340e2558e6a999703f459e4217894e085a2a2c6830a8908ce1cf82328baf15648fe42fb81d2175a01cc03905f532ee341935a88571a2421548458bfe211265cc6490ca2179c060472d81ee1cb20fcc55303f132d61d0927c860b0e6c18244a98952332a659c66d1975328e16f9286804b1a94012442b8cd210aa636c3271db92926524828498c301648e4474585a21d12248c05707f2124421143db87aa0f6c359409181c64a840484897912e448262dc13d026e06c2623c16d214209d476549a983ca07a44d448e191c2478a563d28b158e472a618c3a7175130ae3b2835498433b8c69891c68adf055c2b74c1d873a22325fcc15717952f7e8b984b3018615d25e7d0bf0d36429a5e5c3b1063a4d0a0a4c1e702912ea618e8dc29713165c67a4b87880a47325bec67d0b2e17e49ba8f6b0bcd2dee33091648e33088438c4b7983c64574563928a96db0e6c1848e0696cf04c40d34b6199ce1874676482d905a3bea5a2d0ab20c605bc7824b3d896a136a58cd2510ea24a9251bc60d146d174e2c9861d0ba526be5f78131135d2c562cf82a096270acc1624af78a221f9a570c081250925c602d8970958b165c74e4abf8d3e397a552c23d05f209fa535c1e50eab055c3aa4a558bfe4252520d093208205bc7704a1584fa0bc617882529373363c40788150eb61df417e816b2515257610785e292770ea4971490f8a4e07423e7c4490f9d223618783ea90ff149c0c347fd825604bc4cf47f3878216848ce801d02851fc635e8399241510de25b84368fdb0e8468347e780b634ec21242a7811a0a9c6ed47d9803a00bc0a247cf890a16a461547c7805e00cc8c38a4f0849126e33e86bb0cbe24bc186804d0bfa45e434e852f018e098c1c281471a764dc42ab85e70226044432885970fe206f424d83a31c151eb62fe862a8f4f2904096812b1589126e250854f2702126a3d0cb8703d22dba3c8c3a707622f7a21ac4410869004e00984a722a1162e0de8053037510d62c584348f0f05346cc4785975e08d42de4757873e08d45ca40a980a602a23aac12b02e647648da47538c1e31d23a0c66524ee4a7432e473f95fa2c4a393d26716d91c6e2be87c70a79002e005871b0bea17cc66c471ba45e337a38ccbaf0b751c2e65c8cb319691be61d381e30e4d1b9e19891b919d5189e1cf9277068917de20c83f08bdf)) (q (ReplayFast.packedGroup 6 0x20a43c082fd0eb249943dd80730b9618dc266817f1696150c3038cd2905313041a7848705fa1d8440183e100e60e8c43e88290d2121f6260834f090e1e1e17e86398eb623221f0c4c1090e0d3c03983a3073618e41f0878105fa1d7c3bd8ccf0af91e063c082fc87c3004c1cd83a30c72121c1a7899b07c22f5a31cc4c1090e0c5c1a780130c7221f40bf878690fb01cc1d189b28c7318e4260834f090e0c5c0098787899a374231cc4c1069e121c17e875924ca2d2c3dd80730a82181c61e4619876a496c952448780e618645dc409583ca05dc0b981a703561604075803b1c42121c04a461987362dfc1d1807309820d3c30c86390f0d21a6411875e8c7318e475347d186661e063c0875e8f7b24b45c745e3840a0b12260c7bd00e60e7c56d8357069e0f841cf801315a50f860f291df0e461f448f1434f873e0e8c1a7838c86af0e8c1cf8966869f01cc009839f0746178c447835702461a241cd86b10d4a0f841a78a7f14ea2a044aa8a7303ce17d4747434f8d4a1ac41cd839f0746004c039868902460d5c44785e307c2255c4a4890109d617dc3588513082221a435786a515d618341a7887d15b201bc747872b0be6130474c495787360e7c44785e300e61a2400983a30d62048c352835707c2385a26cc60f15690f8643484eb0a264acc262841d09b20f844ab44d994fe29d453e8a770712255453981e7098605fc83c90a709b248b24abc06f0e562ebc260894983aa48b22f1c39b0746178c1cf872691ef272464748c98f924712462c5970b7920a62fa85f313ce070c4f445e38746231409588c91052178c34848c9825e231409588c903d219ac75348c98746048c46484c5038626fc30789fa91930e8c0e189ca918b0e8c039812b13d9223e1d187bd025626523dec39f15250d5e1cd839f07460d5c3a880730f7a263c8ac882983d2470a411c77b0af91ef61cd839f07460d5c3a8807302562a448ac88010f031dec8e34751930a04ac545435787360e7c1d183570e4f26ac0958aa686af0c741d38d7d02d60d5a36cc60f15711ad64dd89d302562b322bfc029028514fe3078b968a7b082475a44c18cb2195c0ae8120895b05fc0988750875f08ac2654363819601bc1b143ad843a08a401a43638d0e48944a6407380260e8c1cf852d0a5214fc1b1807312ce0eb44f286e313a21c944cb43ad95ca15fc4c5407386c614fc296839f0a52004c28a807303c60eb41d78a950e4e2a3a1d7c1e325ee2b1c56a43ad95962b1c546407383c604ac45887810db20eb41d780731742228c5cd86690d1e404c67f87f90fee200431e831b0e3a1ef48af8711035605cc07186c9098212b429e4073875e0eb436c812b03c622c45568db7116e2e345da8dad0f561ecc8af87130ec205dc0b9812700e61b2435a84ad12911e0609581e310521e041e78bb50efe169c6d643638a7e14a42968013073e0d8c411888f02622ab45ea9323198d223e0958ba318fe219e17e81e326c120a60f1812b0f022e849828c7c8f030f3c3bf87810eb61fec5cc4823959a2a5c9918ad686c70e8c1cf896b073e14b41d185290026274c41189e5131a13341b185ca9047208c2bf899690471c9472e86e28e4b47746d6453f8a5214b400983a3073e0e6c29f8725133e26b472e89588e4b14a455587251c922fba392c52d185114fe1cd839f07461c9429f8a9d15362aa4393c12d1a3d14fe392872718022fb45c0817f09c614fc41447278e4a19a4393474f82fe138c09885010a7f14fc3d547278256172c5568b708e4b26844cf89ad19ee2562381c2fd03c64d02371c725025a04ac56545b18756148e1d48a7089534ab454b448f825601b204ac70301290ede83090370b5241621bccbe1080e2f620a4cfd9266240ca036c1e31161004e2b585690abe0524343801309e61ac4976839b0a4e0edc29c837906fe4b3c6ad806c8853102416d43b7876e132a17dc6890a7101b61cd806d0746235c03782fb014608a416243b78abe004c29c86b10746004c27983b70062166446b8d3f0bfe345a1dbc55f06f21ac4293856b02921a1c27992ed07360edc037837f259d0ede35883a30a4e15ac0a4868709e60e6c00d82371a7e10a432c92cf231e1a6c20d85be869f2b644b081e7154105563068bcc8293004c1d1839f07360d3c2d8814902aa0e9c1d48983125204c4556872716560b6c2028409130e27da0aac55f02aa0e6c1d1936b02aa05242d8839b073e0e8c009834f03d2123c0f1897882ab0e6c1cf83a300260d3c0a483170b620f3c3bf87830eb61dec199855f0afa055409889ef091e25e20aacc83091e2ce20a4c5b107360e7c1d18013069e0efc0a48a8912aa0ea40aa8a7f03ce25543718a7882ab255453c852d028e1d3a0a4c5b107360e7c1d18013069e0e9c0a48d7d0e6a078c4b541498b620e6c1cf83a300260d3c1df8149159a25ac579852d028e26ec2918adc829316c41cd839f0746004c1a783a7077e051c0a4852d12d21d3c5654149873e0e8c00981470b620e6c1a783a7077e0524560895f03c60edc7e84149873e0e8c00981470b620a8c1cd834f077e149c0aa81490b6105564338675074e209c41181e9251620f48168c470f06055484c877b09521602433c3a703d23f422d8c39b073e0e8c009834f077e16c45558a7312b22a6c1d88867155214b40a38a9f025a) (q (ReplayFast.packedGroup 6 0x1fdc8af847282e70bfc66640238d0a0e8419081610bda05cc0118377097e0944399836b06de32ec94c42ff85fe2576344800a85ff09442f682ff06f6338434282bb23ca186c1d2895c943304dc01a4a07826e00024f7cc11146927ae2338ef093d30c8407889e9021e0dba4f4c91726a513d627a898e93cb0e8c4e9c0a50aba06f24e8c1572685272e1849365113d046e35f811a925b0e0422c42978aaa0a5a3dec42507f245ea3c8c7bd161e1ef43c88b6e8f7b1ef41d3892d165527266189153147a0a3461a49c789d6263a090c121137717dc01a474186060c2c06d44838cb619642eb85f70e8111f624189bb090211f47c249bba23212147c444839f16449c241911a9373458c04749b388d2069a4d7d1b5135b048c7af445588aa108a4d1c3a703d238945d4487d874621f213fc283133e09fa4d0c28304fe01444cfc0f922f126760e881ba8fb3074c0dd44fb8fb20d1223cc30f08f1000600084fa89f3000427c499b800231821d6c00107590d8e0008362932f000462d475780021d5a313c0010c4d1e1600087848f8f00043e341b1800206c24c7c00120e51d0600087409317000492b498580022c6a4c1c00126a10036000800c929b00044a64979800249d24b7c001175d0a76000829c88f3000423c43f580020fd24b6c001196925ae00092a283f300040fc496980024ac24b0c0011895255e000927681a3000406844cf8002133a4a5c001172901be000806e922f00048fb49018002293a0fac00103e91cce000873288cb000423240db8002036a01ac00100692376000915691b7028c16448bd947e22de3088c4883af0d7c0eb48b58412227a256c1e30959223e1c083991a5d21f605282c890db0e6c1f54869985a184c621486781ea0c42418c6830a6d0c66518831903c6252a411c001242d1c660008718900b000409d92788fa7043c0b14001800223723e8c55724351f2e11a82ca8f771afc1ce83ea8f0f04bc2e547558eaa0d123c0c13f048a196c263477f8a9a34323aac65b0a251d4611382448e370c5455b47138746346a387c13f0742131c381c65b06811bbe02d91a48817102c78e933722911bae12d88308817102c46d8f168d932e2c2618b968c73105c2ac87d2804700c401181730e6612fa0d0c55d0941067e31c81a1033e3f5a31cc009033a3d9231bd3090585000e0cf800283473e340d190a88c570a947b3452580260b2a282c07d01063d6227dd1570a2513e627d84f90069135643689fe85db0bb403c44cd89aa052c2de44c18bfe18aa1eec3dd17b5121e1a68bd1184a2bbc0368cf088e72f046098e7119c10f766268c4f156231045c5429387360e7c1d180731356280c4ca8c4112cd07ce0f98292839b07340e581c7039e41ea0e6c3dd038a073481643dd87ba40821dec3bd1df511661cf8de888a7245c66943e1821a1b3c1b54379897211ca1b8c0c301ae136a1abc66310090d3e8ac916119d501ae035804d0ddd0c6e0ab895a863328f450c8a070eaa252a169d12f269a437a0d3c0fd09b505ee5b08cf082e70ddc6a4409583aa12dc8f58031270901ce1d18a0080270dc41d1834f140201cc1a7801306e20de41ab8095177604ac31b4095812a0de41ab812b0f0d02560098371069e2ed41bc83570a2a0a8c1f0863d062a0c6418d812b03ce21a419a8173012a1e0a0b9c12b03ce21a419a88b5116e46f41e882d3238e1f243e5871d0e1e069c0d5817302f6038c0208e210d921c1438d84590d8d025638887210ef602521f0c12b0fa10dc61bc835707460e7c29583e106e2114c0f3814702563f3c1bf8487098218e457d44c182561baa243d18d0b4e2322229c37107c20e8c1cf852b06f20d5c0a38453062a07a46dc898b074e46f4411878288a7273c6dc831712da14941bf81e91f9d0dc61bc83e100260e8c1cf852b06ae0dc44c68317138a051c0f4812f23b63f3c1d3837f12ed0dc61f0839f074614ac1bc835700e6004c0f384531736051c1b884cd06fe3f3a229c39f074614ac0a3835702620f841bc81e700e6004c7e7837f0d3613043898bb287c3004c03983a3073e14ac1bc835707c2277463c8bab187210a43898cac87c314ac1f0898f173a04c40a381e31f9e0dfc927877f06650f86243817f02561c0a1bcc357069e01cc00983a307361ac41f08b7717f6268c606817f0a562f9c987813109c61d643af87bb0e421ddc5918b4f0a0a114c0468405093e0de21f0c01307360e8c1ab834f07c230044d08b750a562f943a88bfd08522f5a3a8c3e100260e6c1d1834f180214ac5f28b7513420d5c389cbc3130d0f861a7839b184a0e6c1f0852b17d50f86151839b073e0e8c1ab83e10a2a1d446d687b30b4e1c4c3e491bb0f0120a60f88ae08f0346343d987230ec204bc17e8335012a26123bfcdb31b590d5e039801307460e7c1cd877f0a560d5c54d8a9d12b22a7c54581e525ed0d5e1cf877f0a5601cc009835715262b6c5698ac903ce4bda3bfc39f069e2bba31cc63923691bae98188bc8c6f219c658460785fa1d7c39081e523bd13062608bab170a2bfc0f386ea89830c5c17e875b0efe13343038429187213045924607995a2d241d391bc899b0c5c63c8b3709830e9c8ed4487938e0f860978724869f13341f084c1090e0d3c42e85f30bea181c1cd8c1a8c0f0e6c0e18c12899b004c1a784c1090e) (ReplayFast.packedGroup 6 0x189c04488db068a2ce40fb8539167e0b240518b36967f0a840628303262e18da59cc2270e2646b4181934f0bc92cde1cf8665167d236e1cf86650566236c4ab4627873e199421280a300b60b24159834484ff2c941cf822703861a246c1866502e61b6c044862708b234a40a086550566255c13f83e90822097c59c85370a8a332c2054627969202242ac839f044e070c3448d831bfe19940b986270eaa050419b81b1169613ac59b898e969714dc59fcb3f0bc92d26113930904ba0fa259fc99322f2116c59cc5850815189e0448227082210642888626966f32e49204b2b861a0b2a36dc6db164b21ac7784b21984e32a46188bd28bb7176c0f183ab0ade32a258dc3a124dd2c3634f8d9b09e6263a585cc170bb627e248bc3210d0a0ddc128836f0cca05748f78916886f10dc03c4b01845a016c1a34af58bae10b22cac78b122e0d1a216c3230f1617dc4ab428b82ae0a2c6e1435988d241b2047c5572596044404742f799b632242168ae285bb093c9644125824a1d8c0ab8dc306b207bc16e82f70e761b1c2ca84e90da92b2e77884cb0cde26b47554a8d8612382a3c0c6ab058508e63078be2844b04fc3c084c704720892511ccdb19b233841a7c61d069d1e6e3cd8aea943f241c15fc2bf1a8128761ab84ca8f3f215c40681e3067619bc347812d0e3b1e7c647468f8d1e33fc3fc82f90e3a319c165496d98ba183c66048bd8386382a2c0c1e50b01201662c860f19491b6e0e184ca8c6f18dc140436794460d9a2e5c66b0b9517d632b8a8d12dd13ee2f9822d043e13ea2f9c3a111860d1c09d895689f70e844028957068113262648a1d0c1a287a264c6110c2a2d5a0fbc32309f505ce34481610bda05cc264800b03ee2bd43378b0b258221948b686590b32101425181230f161b6c61941f782e61a2400584c9004605842f685f316be2c04960886522da19642cc840509464564091878b0ff207dc646458392da16e432c85828b9719b43378b3e899305cc2f684c90bea360c45e822b0b9616fa45ec8bd0beb05cc2f985f519b213242f68b01045616fc20b82cc899305cc5858b0d159630cc0b98d83045617b42df8405163626dc57a820b02463d7c2644b1b95ea2c4618a8b0e961b2c2c0b985ed0bea17cc66c8ae9045616fc2028b0c961f04c47274b0d80462d7c3378c8d0d1e1fe42d38e46961722f4580c5f302e62a5a57ac0231651089611288dc88af2d6422b8ce095e7165c9744ae18b2e4ba47054add882a0c8c3c54ad9a62a01e24e3c663138d213618682808b9321342e48f0d08923c52518d27f1e02111c890498989d615342a48a310ad626221ecc66f267105ce0b981c307b12b5e0a3800887b30f6410481730046455456acdef1eb62d8a1ecc3d902e527a62068ad288af0eac8f2428d851a115a216c3150cde39246e889f502463d7c216417393d205cc0118b590e6a2f02560c5f519c12ade3378ab693d327a4670424396b2298c1218bc0956f0c546ea4aad84b209bc1b74a81821e2c022d9c6610b662a02554c3a317252a6e3448534933749640a2490780aa01640e046398db22baa2e5c417099318e4166cc5519c9008e16684c9004617b42e58aa11595172e1bb822f068614441178a9a859b132401182cd082e172c31cc5f315a9172e16684c9155a33945548022859b172c2f98c49059a313a2e5c5cb246a2ab426480230bda339448389fd18aa156c2f686390b7e04dc4cd45cb8992008c56085f30cd631242e58417156d2b5655b8c488b97132427580230bda241c4db84c70246172c5c54ac1955a13240118ce515522ab46748669099213ac01185ed120e27f426381230b962f22483c12b120d2aa620b8c548993008c2f68aa906ee0c849ab822f08ce0d0c46185b91a2645b402d8145021e4b541b784c9049a0c447684aa980462b045548acb95d217cc5584ac78c22284a560ce5d155a324c647891505752ad62ab8ab4956f183c6164ab58d7e466a556c023155317b4550c68504a2390225fc22f097d2a7e72e9182953b08c411080348b7735c495d85ba953717b42df4a998b32166c3c54a9799ca18445324a958ea633ba1ecc5971b890f4e1e983d89523264c59e499b8bda4b6433081610b6e195c328864b13352a3609b84c6951725bc2db4a8983c6269a540c5090cb929fe20985b6920316fc209890094ef467492c4a7583c633fa538c4e12659297e3088a5e949f467427b4a3d840a0b0a51bc54b0d6502ae00d80aa812f1fcc04b458b8b1602ac047435f86be0dba51ac0c3236528c6331869f09da1972517c04d0a25289600982c886bf0c841af8163021e0d023c5c1410f1527be2ba81d50a9127ae82f816f1e01266e4cd851293d317d4627495d946e27ba399c1db01b50bfe3068c8e8047008c0b9c5f51b05053e3068ca480471a24005814f02e6008c344852913d628ba011c14f02e6008c2948ae31912338433487871781053e4ae8ce1144a3274342866d05fe27d40b085ed04a20dec5e0930115c60c844f4814f0e6632da512cc1305fe27d464e8ce116f22f023c5c13900691cce34f8d091aad11ce57393011789053e273836b06de0e940a7851685ff1a240058ce1193a19b40b981610bda008c57182ff073a0dec35f83e507d62f041d283b907760c3c18b80db0ac232dc273878b0b1e4b7a17fcc9d22ba)))) (q (q (ReplayFast.packedGroup 6 0x48c41a8f5f18a509fe09281730cde1a2c401877d0ff21d6c3448389101614f430684d90e7a13ac331801302e61a2419891b50412048c04e85f70a5245e4312817d21520f4430082f90d0609fc92982c289b313641ec89bc8a7b05cc337868b0ff21d6c30684cb135e2b8a26fc92f0993110478144578da6160a092c12515350fde172825287e3078c347428b83c6257a11fc5930c4208fa092c1251652049414583f10b262d0c659861d16d50fc60928b628517049429e8b5e841708ac0c5c55b0b7a4c9c83e8599027a2862092c18b17b614f4092818b0b9605cc3458b8b0fee1d8c3fc876b1391062e092820b0a7a172c0b9868b0fee0fc40c583f70516132434584310fee1ed422b44c98c2228ca1fbc0d110150fc61f884c90b26049429e85cb02e61a2c3fb876307ee32cc30e8b2087ef172c0b9868b0ff21dac52983f7174d13261f88125041614f42e584c9125605cc34587f7194227ec57444c981a2183452f43f1824a082c29e868907e20e2454b8ca50862055c0c3905a87e33bc4068c22f01a104960928bdb024a082c29e85cb02e61a2c1d188030efa1fe43b58d8304561bcc5c5428b92560fc4551412582e614f42e5868b024a1fdc3da828b13822fda22bc1570a410a2e29e85cb02e61a2c105812503160a2c55387f712560fc64fd8bf28517089c068880a8317172c0b9868b0fee1ed491f8bf512fa3062092c1250d1205cc29e85cb0d161fdc3b187b50416062c14583890b26156c2e581730d161ffc3a6868907e2115c2188cb30baa4d34300822b114e189a22bc593159e18344eb841719390fc60b9868b0fee1d8c4028c310a7d04961f8853d125605cc2e5868b0fee1d8c3da820b03160a2c57487f90eb61fdc198812523690fc629e8ca08517089c068860d07e232742188bc1074e0a2a1f8c7c719310cde16182cb0df64d920c5c20b074614f42e581730d161fe43ad8689066e0e2457591b502463d7c1668ca50862055c2ad905b02ca062c0b3433790ee04fc3a8822708b2034418cc3370995082e29e85cb02e61a2c22b8863041626043fc83190eb61fdc5438b5f0b2613245088559082e3c6c9968b0886331a241c485cb02e61a2c40087110ffe1d343fc875b15d62d7458e8b41164e04ac97d81e308620cd436d81770c76175410482f900e220ea105c45710c614f42e581730d161fe43ad894f04160c641ec861114090c6629e85cb02e61a2c3fc875b08ae218c10583f10c220c621f8c849129e115c431853d0b9605cc34587f90eb6082c0b9860f0d161fdc3da87f90eb637340f18755082e2ba4567843102ae15bc091851f09be0fc23aac7f90eb6373455c420b95d625444bf8def0416082409187750c2e1d524a7c6890a6e154c4a7853d0b9605cc34587f710c626d44b1859313b2105c4b389d78ff21d6c3fb8f1b190d258e495896313ae27ee6f781250415276622b8e0a929f14f42e581730d161fdc4da8457129d26d64ec89b493db33d40f589ec90c7115c424822f10c6382c67a89ed95321dd24ecc7b513f627644e0c15712fb10c4290484988ae3bc237cc9ab03d227b222bc4570a7a172c0b9868b0fee1ed437c897d16522a1c4c08b430862212497d497d950625f49808b048df305cc34587f70ec61fe43ad86f91b9a276c4d58c3113291be655389670df22a4a3aac3d91381115e22b86890eaa14da119c39f1bfe1e142de865904651d5611585530eaa1d5e20a841d0a221d5a3aac39f1bfe1e140a0875488af0cec22b860d183e27fc557840e88af115c60947c798622efa216c65b085902661cd8098844b00ac3e340d181a221dc112418f8062063a012c6a30049175e2cc8a7e8a0b01fc28244ef89de175a4f9c2a31f31279e1688b1892c30c845254435807a10d23abc6d30ead0a9e17c82a68f8f00743e347dd81da2cd23c2c6d30f0917ce4b085f28a7b14f419d85fb03862b8229ec1f713ce1f7429e8aca93cf1cf457586d90bf62bca29ec5fb0a7a37ba092c0450ec60c549b381248fbb1f7454d4965906a18344b249a993521834312c9e703c635b431249e7934a07a44f3495f83d2257a4bfc17313e61a423eec7dd1de217ec57049519dea25423eec17303861a443fc875b14ea25fc3068dab02561f724bfc1f712fe04ac4064a7583ee070c39e497f82e62c1c57548dba2f209fa3f7d11d224610f489546db95d6082c58e8a7512fd0d1602d87f485674d8c0b2832519f1034643b80d084ff093c181827c813b02743f741f7964a089c0fb827f070224b418482b300eb014c026807504f909fe0fb8b2503861b6c13f83448f3f1a0c32c85ea868b0d142edc227073e116469483230c4e1fd405182c98596176c164462790fa1c4c2edc30305410d162338227073e09dc389879e84ff2c9436d81f70d1209fc1a242b3844e0fa498482b284ff119c1cf83bf04fe34a432a83570a521b0213fc4eb0d060e7c1138dff011219945a48277066e0fa411981b104fd0d16592839f044e119c36d8089038607dc34481730c4e09dc19b8713068a048c42b880d0bb60cea313c39f1a5219541ab85890d810cde32d833715e90ace694822704fa0c348bc8deb018a354213fc65d15b217aa0fbc27f164a089c1cf86650db602240fb84591a520acc46d887d003e1fd20fbc1c315361a246c18173073e089c5a481c31976) (ReplayFast.packedGroup 6 0x134c018846d0872458c0de4075870201d22cfd3311d650906784843d1e1501d603a83990482172c187859f0db214da2e4c28505670bc40fd424180ea09042a982b30b92377a379c6f31dc10ace03a82b30482154c1cc85110682172632a921a8567090403a85530a5e1d541178785073201d410f82410aa61c0c0a08ded05661d542858757050a0c1c2e447578d7e0e643ab47858016116c90d475784aa0faa3aac24107321afc13683ea8ea713646c14751845e3bc2120c537048201d239ac53f1b0514062808c488567255c15947038e06144a19ec559093d037e19e8d7901be3e2a2e2c7350b8a171c8924735a1b2170c8704727a25644742428f8c87c71af46f983e28de7436422290dc8db7102c6c146d987320e0c369c6bd07d501d603a8534848721147784075848601d2347c4a10dfd19ee3fa83468c77141c8c1462189460dc48fc84da8b9316742f2934f0805102e2e4840a87c728541f145f5a56e0f8a2f9c2570bcd17568a591470c1243da231c4630baa113c2248efc8bab3c0c225911c8b9735fc8bc8141068d167e35f888c8a7f28c429f44d9912e13643d18f0085f7144420882fa86eb0e640cb822f06ea34422c1c41709a515be0f789e70e6d090629782408a7f3c0c89584452245090612087f086bf143c473424186be090229ec65908050fc632c859d0b3e0ace3c58340848714cc29a86bf04862114421424387e20e0c15982431302055c6f98a030182379c4fe424387e214f46f187ab24ca2114447860d0486338229ecc7719260e0c1598b3b02ae37cc060891520c5140648d8c4e89fb130c63944d9a2b610f477e44a381b24a52120c1db048203641e34457867e0d0402c917686eb16d456e8dde81a3016c4b88031028901d61c186bd01a2334c4ff81e500ea46a484a852b05662d8c6528157205501d603a852b06be0e0c35e852b194a0e64159837516c501d61c1807486eb055c6c3845686bf4254340832126a61af41c1839906ea0eec12d835e88c744ac780844d2235115e50e810706ae382a083c757020d10360838235068b0d141a34075908a3bc41cc8309125a089c03a87f481a314b429783f116c6323c6528c4901a2138433d81570a021eac3da851f086237cc67243f187060e649a980f106421a044b09095021e48321f4c67d070a3be21e8c9411da90e8634f855117250e464b7806f0e550d3e0f584170be901563ba81eb082e15649598d9d00aa000445380a7018e03dc9c09196855313b415483f90a910cee1c88c1505f90cc620b877e8633151c0ea927a85f710b41a042a989da45aa146c60d1659088e11185bc8517078c37c42458e1e21dc20a85f2847304f409b896e824b07844b5926a813f027c0928b628467070c1158336824b027c7ad8233013e04940098245044e08e458f860f130248cc59981e313da1a3c0968b3a848b04940098239045608cc04f8b1f150e2604919812b07e108ce11981f7013e05cc91487f722be2c7c5848b5f16d60ea46c04233813e3d6c04f8233150e397459d4233846614a409242338d1214e40928013115a05cc04f82330d2220043bd82390416105c5948b3324e62d4a11cc09f067508ce04f8b1e81a304b44ff409f81a2027c0b9866f0d161fdc8af86df19dd034660f809f8cde05cc34587f722be027c06886df1fa9034613f809f82e619bc345824501a208bc09282390ff208cc3fb915f0b4e07dc36f82fb013e16f432c84a30246157c1e88dad1989027e06881f702e619bc34587f90b4e08cc04f8239080a0a2c9ae83d0851707dc198423984660494337809f05f626ac5f588f5063108ce12280d101120494009822f0466107420a85111295034604f8245024a03440b9866f0d161fe43ad82a902e619bc34587f90eb6184430782391425034606881730cde1a2c3fc875b013e0914092822b00260a2c337838d236a0fc44b3428b82e6091404f80d1024a08ac29480130cde1a2c3fc875b0c1e08e44b3828b0db21a3c09184c4847346d409184c50256270a068c1730cde1a2c3fc875b013e2a9c39391b4813f09140b9809f01a207dc11c828d069e1cd45e4428d97a60a345374239845e0e84337868b10061df43fb915f0ff21dac37986df17a5034604f812501a205cc337868b0ff21d6c11c82a887a3324c1a78c8c855318448c191e9142508e629481730cde1a2c401877d0c223c4c50b91bc81a31a241c4809f02e619bc34588030efa1fdc8af87f90eb60914092822b0386004c19b82f901a226bc907875281a31e6c6758af0813f05cc1228125047209fc068822f074219bc34587f90b4e1a2422b82f717d6027c13b8d11170e0d1a04fc2a907421f2c04f8785080a103418cc55f17fd0bde0688538847308e413fc611147108e611c8beb156e2a9a11cc1730d120e240928013048a08ac0e1833704fe1bc4231820b082e08e213fce3b04f205f2122cef11016183412281f714450916306824509fa0bda122c27f048a07dc47d860d190a0d3c645424584fe3bc4337812502e61a2c401877d10161834122852903ee1a243008227073e18941e882f907d20b2c37d884c848b089c58d887706320912198ca03069e27f213fc27f149a09fc092895d02e619bc34588030efa183429483310c2228a2198c28d074e46f452d427f82e619bc34587f90eb609fc3068ac3236a)) (q (ReplayFast.packedGroup 6 0xce60108339044e2c6c29c4339818221ac522433784b214fa14bc29711bd0bee33a86b71856204214bc73f07622bf45b941f3919a0b0a0dcc92924d20ea41d58afa820f16741ac40cb850e0fdc14140bd91d2214a03ac09f14d1008603a80bd00ee008433d822700ea02f403b80210ea219ea010c075017a0c3407c931100ea02f401080bf020e0cfc1a0821f045e032c3c5410780ea02f4063806b2462193c05f807712ae00842a9810709064acc522410780ea02f40359231017e01dc4ab80210a5e144419c80cb118a027c4c981408197030c0638529148a235c2bb407580ea02240358075017e041c00c8029028a1444065802b037208bc46281f2837301d40668019005202fc08381450a22022c0428d8309b20cf426b407580ea06e411383451a521954206806b00420cdc14b82fb077e21fc41643378b1a1d4a17dc9f70c260b765998c7507622e5a0dcc2430371085e34f8a36837301d403583bf1de208bc1a288c50182027c0a0ca4302f6445203ac075004201ac29784590a524d8c1df809f148620b203ac0210aa601d41a38703045e0bec26540758a22050409c8ef1045e25bc2de402180ea02fc05e8107004203340648572820f365c95c407585ba01d42ed840d099501d616e84591a520c8c3c58227042e041c288850f1b06136469482270cb6085c32c807503720cda16ec2dd048614e21c0c67d10610b763a88347067e3bc432c8add0b7909163cf82670a8906e6143833f0caa01ac33285fd037101d62698075034d085e05e830d03ef03e416540d581aa030c18841f386221ca20cbc26d03f504ee25185ce81eb0fd416e854481e331cc3098cde81c33c0c854816f20c101d6234840280d701d403540bd9afe45e4026834680eb195435080f507320e048c5834104d60382035c38101ea01d428a839907921994035834926a603c42ee83210d0e09ac12c81fb0db20dbc1d2830d22f209cc497815d097e119c10f80bf018e037441189850e2a245c3f18e1d001604ec05e85d521ee439488389f303e502f60cb8217087a1e3c2808c4924e243e4875910b1f4602f46964197a1c6450465191448277453c874914d19464522035c06b1bda13ec00f80f522f20314061830f078e07ea035c13b01ea19946f691ed045e065c3278659064601ac026899b082a16f209dcef101ea0e641138309165503d603a83990cca0e0409d81f7048a371c2ab86bf0f760bbc1dd83b9255203d42b280da848b07dc09d8381226e4d4c29c909504da1b62074c0e9086907de09d838100ea07dc17782450ace48aa122c13b0fa207de6f6824502760e041cc84fb044e0c240198b1b03ed0916778884502760e0477882450a710dd6332860109ea13ea0fbc3e30a7106661de905682770e641c081f70caa0cfc1178399070204ec35f81f70caa0cfc2fa819903ee0e641c08655067e01d409d852d0ca21924183826d269e116c2f0800a83ef0e0409d8375073207da1bac37502761afc1c0807507321994691868706424d4c1cc845704aa0dba1bac13b06ea0e641c081f686eb01d41c0813b06ea159c69a43758d7e0e641f241f78d7e0faa09dc38102fa04ea0dac6a30d3e01e4238868e833301e437b92b704aa066209dc1f7108a0e040fb813b1de20e646c58227113e02740da41f783ee119c0fb8399097e3bc20fbc53902760e041cc8ded05f607dc1ba822f043e18042e4830f22e61b6a1bac399070237b417d807509d6377c4f68659064610b46c18601080617244d9840a83ef04ec1c08ded07320bec3dc8139028201d4275866510d6263c2ca83f11b060ce4201846903ee0dd40d3826108150dd6127920303f507de6f6827d0b960c1c964413b870201d41cc813b26a60c8434381f70a56425422b920c8567030415941f782760e6425f81f70c0204ec0788399097e134c1ba8d8283ef0e6425f935300ea245c0fb892682770e0409d80750a56134c4228754827704ec29c4375884a102a09dc38102760c1c31483750eae08bc26987348eaf377c141832304a50dd66f683750c0116561f888b9064a0c8c2ca462989a618a43ab886b083e1b6a3abc4d3070217ec3aac41f0ea518a66f6813b070201d41cc83f111720c941918595003e18a412a826d07e918a61cc838109a60d1c28888c50ea50ace280912e827714e41c0807507320acc1a38197043e1d5409d86288eab128c0fd413b87320d1c1168ded0682255c10f813b04b6093c317854482770e641a08957064a196432783470eaa260c4c4813b03f51d563bf86ff01c90ace1c0875506460ce413e82b30eaa0e0419c828709a617ec6c1851109b11d5609c81411bda0e0403a8399067e47b44e3821f0c5318042e445cb8d0606c42f544258a224c921c1d0bf088a42e20a4c14902e205bc7da424187060904220844b22690e0e8998f07088a44c215fc90509ea00d210dc031084904ee314879e80eb01d410d813b07320e0c15f85330eaa1eec1368df10c921fb215fc87705f61c3a09dc07504360e0c2e5813b0f76155c1cc8347143e4b2a09dc0750276086c2e5838305de1eec2ab86bd073219943aa82bf037a074c95447558706230c32a87ec8b9701d410d86bd07060e64299855b027e0d0432a8cfa843701d41cc83810a6e155c3dd82ef0a6a04fc89b9321037503fe02082af016a03fc10d443986e2) (q (ReplayFast.packedGroup 6 0x3d7c1e681bc88070fdc04f43fb843a08a450383ac87ef00841f4c17307d10fc691183e487d30ee41668a670d221fe47af81230c1a029457588b50bd10f8e09e8102879b044495d43c78c9223aa1dec907047508f611e85e48773168c265408f86ee023c8b142cd82e60b341d3c5a3081d0e8630a8a12859b18340108aeb18461fe43ad82cc870b01643ef814286db1fe4401875b0ed61df419d435982620cd42d58e3e8687062c26542cd93fe0aa66e68b6281b70c3c183893701b50a662a682a8847f19e411f402b803a00aa103d21104be484c0be412189de0482100c3c9151100ae0158718828319cc3db40af9b8e15840a040ad9bee02bc056877f06b1063e1ce8abe831722f405d41538d3e21c42768978817702ec16682010d121b040a98e0b0746369c0c785110315063e2ad83a30de20e8423b807923e61f641e141538d1214e405dc3b90a5202ec0b9820108561a343ff874d0fee457c3da842b077a0d0c1d3860f1ce2307a05dc20102e6054c1dc82cd1c160e8c6d3818b0a52107420a806f080a00840c784ed0ac60db40b1896f006a16e4124820705120a645e38385103a09ec16581ad08561a343ff874d077a0f1c5e98ce90176309a1e3c60f15d62f346208c1e877305cc1dc802108561a343fc85a70c7223dc7198804877b316463a8c6f185a234463543b9859a155c0108e0b077216f4328858915510ee62af855723224aec2b391630ae10e9e5d38bc9171649b45d940bb8d1a1fe43b58ca9189e2bc405d934708621fa41e5845102da40ba166c2cd0cd6008431c84d52602383a1cfcaf126022f4a1ccc4e7265908e632b8239098d0e169848d51054200bc3d240ab883a10541c8408f8156023a1bbc557073a162a1bad25909990806546820086db4da44d843598a5247fa100c15304020e7470582c305960dec1868347a61209f2100c1531c160e6c16182cb261208041bd827c811f155c04789b882a7054c7088b6282a705cc705809f16da0a24337868d0ff21dac707815315290d1618482b88687183c677434193d22b2219fc1311b6e28ac3454297852e1e442188366800b07bc4f38004867b1afc10b433187f60c960ff8972842b0fcc10a8d028647048c02ac33100a9090e2a992b280b7043c94d405780ae0b22010c05b0042119c12142f9a35e378a17bc55d09f211b457c9263035a4abc6ec422f9956314202dc02108ce016c534422da246447426f87ee843309641169178817f02fc8bc41999cda39120c0c6dd07f6168202dc06b00b6119c04f40bb81763f34763816d2051016e778822f00d606641bb83210686382c4f6805b0b7a192c0c0824d246e0db40a2c10f2631016e778822f03320ddc1a18e0b13da016c19088c3028a043c03582190b5e4b5494089471da10866778822f03320ddc1a18e0b13da016c19088c3028a04542028123097e1a9401186650cba199c34587f90b4e18ea053cd9d00a608640538499018e3112122c617138508b6940836a83030c84461836f263a0c841b5806b06864bfc1b7818104f9089e336866b1931087e5e0861514590666035809e82cb0cfc49a8a0a804306640b2822f00420e14035809f184a33c45b483ab02f633ac40a877d14d24bd41e683cf05f2078c3898a00833321ac0b2c06b013e00841c288948293185453741418ac6036a068c51101a104d63418534820f05242cf8e9681eb275421889f081174c5c065407594c2185452e402180422114045402180d600841cf8074819f1ac4250849f06e203ec4c5408b80420e7c77840899b62127a010c08b108a00846948ef080430224010808b0caa341a045c08b018201ac04f83bf0281022e07a80210116022409a80cf068103d60b2834701ea022409a808b0d2a096408341658116022409a80cf004104d635d83e881eb022c2fe80f5068e09cc083c06b013e290c1928165077e066207ac0210bfa022c067c13f0a69022e04480210aae199404588c30682087c1168135161a041c07a84fb019e4bc207ac02d01e9041e010808b068204d4461822d043e21ac044852d0aae01ac1398227005a041a113c3bf06ea027c521845c811700840448227011615144578cba811701ac044852d0bf6008404584fb013e249a045c08b00d6022429685fb004214a419186590d06091437582f70c4e01d217bcd83083e161c26c408b8bf6022401082270abe1954294808b0b12205a113c3230aae13ec00c8107810a25a2045c41f067212e437f40898042022c27d92f30aba0222045c0330042041c113808b0bae3bc2045c021020e00cc113808b04860bda120cc93122a323a113c2270c4d022e04582410a8a14dc2ce80bc848301ac010808b020e027c2fe8a4310d6360c36083bf04820fe403c8816848317f42ce870f0482039429842418bfa157400f8031005a10e4298824104ce172a19cc65b0a790bde17b8600820f0d14035809f25e902f62fe89248113022405e408b8042041c06083e9067a008419c808b020e03042fe867d06b22c04598884500622a440928ef086b303042ae92ef093213ec25a859d20d9041e03583bf011601e401083390d82205a045c339004201ac04584fb013e12e431780c105e60d642fe867d020d0d6603583bf14861b0440b86551972117413988c286730ce41a2c84509950cfe5de8c0f074e2d5219ec83909f5) (ReplayFast.packedGroup 6 0x42dc2278ece85b32da41f48b58853314ec2b642018c02002c80441dd84122a920d5c1dd035605cc62641dd989e360c0ee8bdb00d62ac40d58c4d18461fe43ad82990412080214cc1dd17b601ac55881ab189a19a40c58b8b180a048c3ba8787186507760d58c4d18461fe43ad8d8300422ac40ee820195da2e2a0eec3c90356313461188030efa07744db820903162e2c1ee92f905120a9443e8a3e83bb08040d58c4d03ba0d0c61686130c2e310c1158a3e83bb0774621819b035631340b9829900aa048c42e8b8a853306ac6268173067e30ca126c67d0a8906ae10081ab1715092633a835524ba46fa10dc3150756476a0d5c21b062e197c61f824917b61af41268c33025e393c6dc82fd18761d7c0c78721116e26dc51f81e509fa06ac2448c2c849b0c5c627824d0a562ca461b83b113a109266278317075207a48ed812f049230ca145c5970bf219f42f9426d825e2664464426b94aa3bc2126c21b187e360c62784c10d7a2f6c0f48249848614ac61b4243a67e24ea10dc52d186e086c2978c32843700846da8ab08403008455841f98b4e1d6c1ac41cf8256181a05fc019017d07363be87610ee60cea0cbc3831da9060e325865925ae4b520a6c5cd095e38c2092c2d1086500f601e81c081d7269c10081e5180d017637c81e50516302a02bc05d00ad037e06f843f089a3b3a06fd0af088e3b32068c3bf08ba0a5c37a40bb8036086a058c0c5100d02a67eb8ed302da40c204ec8bb033e11140c1406380c601a477f405f85a2167201fc30d007b49349b84037807200dc299856d08ce47441b440379de214dc34080370d3a1aac05d8251006e14cc02f84d3049a092401c803f013a2bdc231856d08ce03041508501246e3c1487a912520c644b488a911f007a03ac04082d9094e073c6bc409d8a6e1a0434e86a90d5602b201fc5370a661a0426980390cbe02741e080d10ada119c054803f075902a60708287061602a40588625076e05bc76c85a91df900de299803904a2017c133826104b600dc06f83a309a615b423382cb035a030414c836481bf14cc1d1855b015b267495c403784ce17b412885370d02197c12680ad028e15b401f8143006e28d405483c11d46051c2a6846709da134c26c8d3f029a48dc1bc81cd105a2d1417080df26d61e841d48bda81bf42947648f5d179e129c03e80de807f13b401f40ad8a6602762b684672571017e29b86810492017c34e80ad013902ee12f8259165502b629986a90a6e1a0432f80ad027a04dc57b8035024a0dc417b40ad814a045a04ec2510a6e017c29986810d3a1aac354865f077602ec068850b032e027401f83ac813b094404e80ad0111065e29b86810d3a1aa432f84a1015b014c05640bb84a214cc1dd82490ada14dc340865f09da00fc4dd405f97be0924128826104b61c4c02f80d1028e156429b86810cbe128402988dd015b00fc0a1405f8a66096c13382490ab202b4216805e815b0944130825b0e260eec29b86810cbe092405640b1a11e3d7485187cf214d02b620c8509007e00d2047c4b50c6100fe19491a2807315c452a853506f6133c2b88579099a008c121841b0176065c01c830d1afe09ac7c680fb0e9642a4058803f0fde140201cc37b048613340118571099e154c27c841b0176065c86f823106920a1478182b521e61ce491e86e104da023c0568f8d0072167c11681f88b3f00fc854426d8cc2167c97440bb8aa616ac05d85b3125e105c1869174832f10ac011837b041208c413685b50f7607e409181970d160e943fc875b066a2bac3b3839e8b6719841bd827d017633d42cfc3db041d133e2cf8570848715c4121826704b2094452a830d0a6a217c52a85cb14d1090e2b88a550a6a0dec2b88251099a008c12184cf0b9609542d945cb8176172620b85be8b674d643e980e0899f0dec52a82510a6e0934130825b26b202ec3e98417099e03041b2c4d90a022d12121c57114aa14d412882490ae20dec2cf82430aa613342d5823104aa000403785b306ca07ea2d5c7750175017e02f8000899b15c41bd859f09f213322cfca550a6d16764f384328b2b05bc6c240b1a20643848979125016244b22c5c6a91b2103c61a180f08ae30dec2c586bf0ae1162e29b837b0d7a15c66c98ef08acf45e400a8a2e8ac72f1c97f82c68a8b17e434e453d8d821bc217bc3a3014a46b417b81bd25220ffa182c3a3014a1574954419f833e42040cf8d951f8d08de00e823701460c12111c59b044514c63ae8dac89fb1a7c2a78d8a89f7078404e8088893f1a1c24f44f984562db498489ca89eb0f340f0439f873e280a26fc6810d761a7226bc6bb0981133635f84c114d1106e2fd8aa0847316bc11c427f84fe307a209c413083601ba25fc96b0939016e342805a890746840d540898112134a141c2510042120c6b89371050512e635e8d92893f0ca497543bb878213ba057c55b027a1bbc263408f8d7e1eec1778c1d060e0eec057808e88cf07440ec84668933099c1b744838652043c22c44778e962022233c54d08cd0c06354830088e3335427e8c4c88d308140f9446789da45c222cc2511c35016e02d8e1a88af244c57544518dae0c4221ccb1526124b1a216c0a3000110962d18856881f08744c18de507591036017832704924a6a1a3c347058502862ae80a111250f3605283a30aba))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0fb85110692145423f86d108de0124032822d00660fb416492e7016e117c71081090e0a1b1c0f781f10c3e4c24311422d82fa1a7c90f86c500f1067e1028a24828707848d687130962069a072c05709d605a4240822b01ca16ac262852b25e903960b4852900260394295850f17260dec36040e580ae05a4395859b002613ac11580e5083a050c289805380a60b220a1c52b0d52156403092f481cb015c275816909021cac2cc80130456369c1c8852902ba127c0fb852b01ca09842df85cb0b92144423884d3063d03961158346810b1684192801d08d1015e32c8057110e0212055c00b04590216265805706520c9c19086590ab24bbc2fd8799006a050c07289e508da0bd202bc057064e0ca40cf8085006a104432a80ab0995067e29480570a2214340cf84ef1b4201ba0cfc3270652004c288850d038214ac14782c90456134c1898471033e1352189c321062617a202bc3270026015a2fdc01309d6028c2fb805905910ace0058601056517d629383688be707ec36045e980460d0c34882092586385a17ac32905e907de18681f722f1060e1ed8182879743f488783cb2149178644a92f5004a29a21b2c3651ac6359435945dd818a4c6a22ec45d12ea04bc4aa45db8c2a33622ebcc9f174a0ea45f845d5978a0e6457345c585fa2ee2053c3bb014d16f60108ada8b6713b43bf84910a910e2601083888b530dfc010852b006d167e1be817c899b155c55440df81be1332121c1e904850f0634f83c08127072c049402b805e00aa10cc34115dd013e0278218890f121c50041538cc6054a2cec12b1ddd163e01186908b1b2bb417e85458412048c44d85aa80c308ac030818a8a3f0dec12889ca88a31aac35484508a1705b478145018d36401a27ec6631569133e3fe8958899b42e485984411da912d667a818a892f3b3c0b58eac8913475c7238407186d120e95385b88347068c80442d38b8a0b4a240c661158911ae3ce82c688cf008454344658dc62b5a22ec12d025629e222bc30d00790d0617b834105762bc21a0caf102e6308c3fc85a715d61cf402a8ac908ba2ac41a08407157200943018456845f0094117445795e219a4549845d15a60154564896702fe2c8c3df87c30ff61dcc34692e108ad117639e846508ba062a232caf108ca2b6c21689670cd20794753446595d62a4c563854f0e7a1a7c3308e05154e2b94578445d8456282202ac6390e7a10b402a846715d61564331869f158e3814232405588ce14a491a817300aa1e34345405595a60154091841712ce15641dd8d9d011a11740d4446782e6259c4708ada88cb2a9c57889670a522b3c5bc8a9288bb05fc549445780462a1a216caeb0e7a009456343a187422b8a215c053022206b40a141bf8aba0e8c05281bf10f910869958f0487d3144401083e90fcd0ba606282e910310f764f7856c81230abc16a8090876b130c0d54167804200e40b34069889e06aa00bd093002e01a477083b5208205ac98b8fe6876b01a4770801726da4c620e2c47b068501a6038909308563b8200bc1ab085a437406e86f321b203e40798069094e10f422190d31ede424c86b90df00fa005c95e83b521c20b540e2930c876b03e48698069085a4374253909301e63dbc03e80170dd21f7496990d4802f01441da847b0902436c1fc8017084214447f343b5876a09cc861401787ba005c2da90c2885b03ec7709093018629040b88fe70a4e1f4a215ca4102e2149c5408fe6838b07140e39083121e41021eec42312e211ec3768fe6876f35d46b986b2873f19848b34367818244ba0dfc1bf0512350a1aac9ad10b908be115818a830b008c0d941358bae2a7448040738cfa04d2030c169004a198401081c3045601842df85c9080a01cc1178013028e0d5426083bf03560e340c2900d2022111c2218e8d0522403a0c2c367030a222c0dc43558b920eda117c66102d208ac03085bf25821acc24b82c880e70e6c184842c80c305a42ff80610736115a030c0210bfe070c1cf8ce702d219842159165002601cc6538061086208bc5ee8ab3091e2e32030c39f07ba17fc0e185af085608ac0b4866122ca15541db835502f6004c6538ce70b1e168c22e86770bda17443eb87db0eb61de4030435587ba16bc115835480c30084892913f21a209ec13282770712012478c90e722120d24168816f00c23c6c28f445d8bfe0e7c0e1817b018242ea215c5ff0856004c29b442b8bfe05a4215445796f610ae1ab8538873f05a41cf801306ae2dec1f4c5ff0a710e7e115802503860fa43ba85ed0042048c2158457073e17b40ba4457885611741cf861d08ae30145e4445d95d621745e6421580d2020c10a442d8d66125c16543e98bfe14d21eec22b19ea17fc0b486610a7245941dbc0130a6905a6328869f0d4a070c1158865018216f4103807902d20d16165827904ee05f2103c6550c920d1415c8247077e081c13b8a84804b198405283b722d219440128886876f0e8c4e98087248e08ac38982e3076e06341ee846b0e810f76232926a876f491c1d189d31ebe04448b180c301ae2fa4935858d076d0f065f491ea876f136c9354383825637340f2848286f30dec6c94365906a100c37143599486100c4fb4355918a030219dc4b30e650c2e28892ba85ef2b1c57540b9803a02e20cbc19705ee111c2218ed285ef) (ReplayFast.packedGroup 6 0x36d4454407b809e2474484807b11fe139c03f80830042150c56d87c30ee61b0c5dc407b80d614ac56d8c8100a704bc601404f927a1af432f869f00f6250c459804f1132008402988f90a5600e2029c07f00fa2214361818f0ee22d94425404f80fe020418e83b1072e1db43b9919f102a4b8c481806b0a5622148f488f88087008444240318cc614e200cc0190afd007e2e28ada801f003c2ad801303760074018801f077d00c6018801f803e003c00984eb015e04fc09b8043009e0c24029404f926e06c2021c5290ab6144400780990086134c00984eb015e00b409b852b126e013c042896f0db5021649b8511010a360c294855b0a22003c04c804309a6004c27580af005a14ac027840a810b007c09f81370a5613ac009800f015e007433182230b6e00d419591f1009d014e00e801309d6198c34188b9065607f451e4043814a02240f040318a22004c2ad800f09d602bc016852b003a0e2404f8a43221a3bec0d58441221d00b68bc80f30379007e007801d0a521a7c09d807913ca41ba007c52b003e04fc0d68137027a021c00e84eb0cc6003c0168683036200c44cf817d11720cac0fe819e8063004c00e801f035a003c0168031013e0efc0218a431c51010e043801f027a04dc0d88683027e06b400e84eb0cc622e419581fd0bc500c623581fa805b003c00f81ad027a007434c808700260a8c060802d009e00c4029899f0466002c89790611f1a4404854911d0e4e44ac03281c705aa010a029c02d0062014c0d540318a52003c00f81ad026e156c00e801306e2134c01891eb1bfa0d5c3ce85f280a7021c016804f001e118a027c20b0c0100c607e8088805b144400f400f8a5200741c4801f035a0c2400982c7003a0e2400f81ad10be0c24009879d07ce1a8444f802d04de09c433182a11b06031406c800f1a9e102a00fc4eb098e014c20a84ef003e00c4027806b0a52007433180a900a6004c2ad84eb098e007c05584150a56007434c8084815745e407981c081530e040ea91eb08a90216300800b020d014e27584c70a5614a400e8f5f00a6108c11584d30d32004c0c581f708e2015e0cc80a880a73d7c2758d37098d013e00e809f0a560e241df8a431c5214ac294853c805b4c4c165401d803a039429580570d0e13ac331802d0066013c0298331098e0dec3008084809f00b400e80e50a56015c34384eb0cc6013c13880e7009e007429580e5005a09c405580330ab61a1c02b80e5003a013c1388013004222b41fd826f0cc60ffc8d680b10066198c2ad868700ae00740098021115a0fec1ff91ad0a52134a073c3310157002c024404f8156013a058c40b10d102ae072802d0a561802027c033003a0394275855b0cc61a1c02b804f03fe00b4198872b080246b429580130a2a02ac073802319ce337c2f88c2e81570c34556890f0379021605582b2806700b400e80e50a56015c34384eb0cc600cc042872b03fe0c941988401016200843f983bb0efe03a46bf830d04e62ab412c80c5018e03ec0c9847d0c5a04cc16989be81d31454300800b01cf42a478191232252039c88e40b18066198c275868700ae039400e802d0a56021419885290e5607fc200826f0a2a09a4138800b135242f476a90b3217203a484f40858d0e14a4027826f04e211d402480231049013e027817c806700b4035803300a71a841bc4033803a039402b868709d6198c39583310fe600ca024ce3b04de116a019c4eb0a261aa41bc402d803a08a402b802d0cc61a1c019801306ae0124128815d06e615640f8849e809300b4019855900ae271c2948da080670394265402d803a13ac3518e81006600b4018804902fa095c00e84eb0d463a04019802d006201240be827119750126139825907e900ce02480330d3e194434380c71afe05f4029835d086d012635186510d0e13ac29485130092031c98b817d04ae014e13885e680931a7c2e7929c80674a7434f85290b9d0076019851f003a0124295879906864bd2024c50d0026012402982cb061a18da029c01301ca198c029830d0922060c359817d06a20d7403c4053809200cc51282e30871012600e80e5002613ac02486a30a260d141a48053092201e41239345040d014e15183c906120b0c1659309061a187c23f86cd024a0b4452c9214809300cc009801d01ca14ac6d38049058603c402b872b0bb21a1c27586630f3217dc0fa8277093d01260098da70066015c39585d909d6198c63680e50a56007402489c70bee03c2024c68702ba4a7c1b9403381ca14ac30080e51b0600cc00e80e50a560122019c033003a1e64277801309d617dc0fb8f5f00a6015c29480e50d0e198c39583570b42081451282c3092a14fc1ef89a880a7039402b868709d6198c23a81970e561cb40cf85a08067004c02b801d0a52039434384eb0cc6014c26385130d46360c39580850066007c058925303e5014e00e80e50a56015c029804980160122029c6870cc606043954049802613ac351845b0a2601440fb403381ca015c34386630e56060402b872b003a0394343801309d6198c263840b03ee007c042401d802600cc00e80528067015c019872b0a4e004c34386630a1e1acc024932f06e607c61e981838a5214ac36040498cc600cc02b85270a1e1cac294852b0091039e07384348093004c35993090f02060c36040338a4e)) (q (ReplayFast.packedGroup 6 0x7f606c8d210356110c68c40db9a4a099468740d98cbe198c2c3853881af111c0d540d3889a06aa01dc441035500c60d586ad0cc2198c7348d25087a394420f80bb044a014425f400d905e149c01d8031001a034c320864706de0f5c384403b80620944069403181ae003412e826101a60c1c0188d0f04aa374c01d85c10a2a19147178e3706b64b6c71a40d78062034c32286410356036c06680d7042203642f340db801a036c0648031001a0c3c18386af0d4e07f413b8d0f07ca36ec410859483fb034c32286410bcd00c6006830f0cbe09d498b81fd00620c3496541fd8d5a198435786a70cbe198c332814706c9003610586610cbe085c0068277040a03f44a381fc840b00340d5827901b309dc102400d842e034c31980d501b20c4407c800d041606ac3e28e391c6a113c68740d98c8a190406c82e8801b035431986450c8203f4006928f0621085e105821703b60c0c1e24217842e082c3e242178416389c32f809f148508463228641001a17aa105c0d304a2191432086470a4e490c22c40d381a6197c330860081a7034c108865f0182082a108c65f0cc2002a105c17b1cdd034e330866502e60304737820b056a0b8c6f082170446100c1a48e390c261834575821104ba0dec13a8df91a4a0b7c219873b257a034c6a582b710cd088e66d861d19c1085e3308cd90c1a3392105c66302e60304737824102e6383430286651cba2baa103c7d50355081668781ff9c6a111471741fd86b2389a0fac673076246c20f9c021007107c69248ada83cf1f942a2801083c71afc0b484cc83bf008472e8340837f00844b240a1814208ea0a6c14d145906d601086890432397438e41ad80420d02042cddb010a18ac7bd41a98d122a7c10c40a7971212d42ac85ab082e029a0d2c3f70d120d0416c83d913e9067e3448600832f05cc1a182090fca0a345ab41938d122b5410c418f8cee29c20c6c0c9019a15d20c1c5cb047212d20c0cc8115b62ee409782d682a309440e88708829b18445e6413f8aaa05a443c413d8cc20dd2092c1250c85010e021814c8277010c742413780861cc2098c04302a1049602186c6823f010c365410b8a6e007429c40f1a23a132489140e9818e47d40da40e793c603967248c7a816f183466040b18d1a1fe43ad80b7066a0c8c05840b78d1a1fe43ad8aed131a39245cd40b182e61a343fc875b15da2ec43078b90815f185456840a9831646041a784b4813304bc4cc40859bb60a9c15590c681071a0c72040818c7a145a03fc0a5259501f609181be80f30444185404f83be15f2021c04f00861a440b9804280a7008410c404f916600843fc876b0d860d04021c04f118e01e402180530042213a029c043010201e449e807d065a014c42d81e702560e0c428837f00fe01f47ae907908563f3a029c04300f224f4029852f0a5a021442a40438042221404081e3008601fc03e812b034a1c7c390919f0f060cd448c82b11435010e0218081127a01fc03e81e3025618540d2871f233e373444c84d712410206029884a80f3250c499804f00f201fc04088b30726231a03cc08301021dbc3b4860d119e24ac03c8885013222ca03cc93d00f2248204cc921127a01fc04093750412234a03cc23526e9014e49e804f00a601e2043c12f043501ee0978c8080f301e44308611126501e603c807f00fa01ec06181d503b206dc7a68f3d262e05bc73b407b80f601e4043906f22fa197c041807d1a8a14146b0811f0cba15cc03e808301023de406c84bb162a3e7c7ca892b139a170c7b98f9d04ca3e22043c573096e12cc6ec407b874601e4043818d0ac6020c03e809900f63e4204cc3a300f2042c043c55100fe01f40408f4f258a3d5403dc8c712860ea44594079814a23b4307893280a7014c1d18d07010601f4040869f016e01e469c807b1a8901e605b82950d3e0294043929f054201e406c86fe810f02dc0418081012a3822029c04f00421aec297852d010e014c4374087910a04bc04388b280a701fc04088bf11de215445186c311a61db4108876511e630c42608890809f013c49e852f00d6014c1ce855708ae020c0408d070d3e02dc31186f700f735a41e04053809e24f4029806b00f602c404c8827109e362c096854b180621d204cc0b100a614b435f8085073602a40578098810b01fc03e881f010a2162058c027016d02be32f821700fe01f40978c03091220fc3d98723169d02a62aa8d8a813301fc03e883311c6021617c8b4e80f7013c49e852f00d60214437405380d614bc029886f00f6021641b812b010e228a03dc06b0a5e0a8c0424053854601ac296852f0cbe014c04c8827156a0e742ab845700f50266296806b00a60a8c297812f010e20ac042c39d0aae115c683807b810202dc1c5862280a7014c38f919f0f5e01ec098879680f7378c439405380fe01f409681a8809f01ec027893d004202140298885010601fc2a087bf0f861e243b986c31be624ac04c88a50a56228a04cc4e723aa2282029c07f0106020459184ff0f8210143b4805315d61834444887b119e146c495408590ea021447e852b11e204bc4548087997e1b0a042c8750d7a01fc040808511e2235445486c311a61db43b787710412467c3a3872105fa1674091883f010e1dd4486860d1215021e2ad808300fa2394261848b080a4d243298512810b) (q (ReplayFast.packedGroup 6 0x304a054c0a903162e24438818280fb1dfc018404f877206b4201858f0ff21dac3ad8a670c1a013c03e8bcc809f013c2d1880c809f18340d684030b1e1fe4533804f003a07e4647404f8c1a329402784030b1e1fe40d6876b0eb6299c2d1860d179a01f4406404f8806163c3fc85a7035623040d6875b0c1a323c027812301dd013e0d6860d0806163c3fc875b009e03be17e8bcc809f100c01181ad074e163c3fc814f0efe10142d685a5041a084c306875b024e19b4400877b0fee457c4018a67065e1b542748bcd039a10941cd819d19a624c4597804f0afa34ac8ca811f01de04da0a7c1ad0806163c3fc875b0fee00c40aa8aed029e16940fa414f83fa100c533801d029d07f6201858f0ff200c42d381ab23c20bfa000c55925de00020fac66d0731078e20381aa80ff078c03f84ca83db06a49b841e78caa0f8470040e78aaa039a03bc30d00ee1ef425041b387464afa04bc52f12c901f657682fd041201f2006c00d012d06a60068a76834b0034182419d801a0cf20cbc00d057d064e0068a4e82ff00341ed4175801a25e20b1c00d22d104a600684f68237003492c40f1801a1612073c00d1c09039600682c0808b003432e40258fa6058c2788512802303c40d5400f8022008400782090456064a008c00f0316004401284b50b9207ac11c4025801e062c0088025007300840d44011801e062c00881730d12008410c803903ce2c22008c02100221a2410c89cf07b22cea008c021001e05cc0c5847b113643bc34587ff0e9a1fe43f0868904320cfc4ff898113fa280c42383150fca00442c9823f0c3a174c48f8045025217446e581ef09ca138c08f82150e92184497e860a81b7153c018400f813e003c7784027801a2ad2007c00f00d60692007c0270d1214e40078536804f009c0b980db0612046c1d281b280ff003435f839b00fe45a405289e5052a489c66e82c881b70fdc670402781b60fdc0b9802716b6039c4fc402782e6036c072802701cf04ac0084027801a036c072839b01ce0cf401885551c0a009c1fb8173160605fc0f68daf04f6368a073c3f7032d03960b983f712f6308c3fb915f1b82264206dc3f700d62b8a06cc6810d39020e0d5808309a60cda05bc4d9035502c635e839d073e19248cc40af83d234ca018c0b7196e00c40578a57004a25b2057c2a31ec1029e20481aa807305cc3728774806300845698bb300622ffc4f1848f198900c67b080b701b6029c01c8cc3198a00c401180ae814f00e466180a7027e0d0c1048cc50cd200c401180b0815f2eb44ef812b1809029e65780310072330c2c787f722be33140538e63016e32f420d8cb6814f00c401c8cc3004633140ba818505c2029c151858f10021dec3fc876b0cd200845698bb313c6244418b8c051b920ecc73d84dd0af6067407788290729029e057802101ca029c06c40e59cca2baa057c021015e295c01880391986163c400877b0ff21dac66280230c2a2eb44ef8317180a37242be819d055a0e52057c0af1419036e01c81ad1985029e01c8cc3198a19a40188023004202c410480a70685036601c80e7198500e601886bd01b200e426081ab1766278c63d8429196d026604c87c8807314ac2b6802115a600c429781ab0d7a13043d680c10042051c296837d01b6359480580390e1631ec42084291155036e095812f138900c601880db19860b3465b40db8062330c06c8b4d13c605cc0f380e481b30084569403180422b4c018852d192a036438d8b4c81b300c42978c7a806300c4295867f00422b4c06c9199196d03660d58b4d18f60c5420491b6806332546628021006229f40ab8bcb151d00c606c8031025625dc5fc898c806319cc0d580db12ee055c8da87590f6a1484218803081b729ac8f187c90eb60bf457f40d980422b6c4ee8b47062a37343ac876303ea2ee2018cdf313c1003606c86610cbe00c4300827b04ce09cc2e0800c8063036c06c80710d5a198435786a70cbe198c332830d1cb2002c72d8e3904de00c449783b703820e320e2c1c502ed003606c800d061a374c70980170ade34f20e2c0990e19036e0e280db01b2003435686af0cbe198c332826f061a115c16586e303fa11946aa8d5f055e29b20e2c61b0cc206ac0e282bb158107160e2861b02ea036435686af0cc6199422b86b4838b036c06c800d0d5a1abc3318665061a09bc22b81c503fa357c0048d5504c635640ffc2d10c3105b607d8b3c81b7036c71a81ab02da110c717416d801a384c06c86610cbe05b471c40db81b2003470986610cbe036c0b6c2730c02374c13385c1002e15bc1868d3c81b7036406d82911c55036e71c81ab087e38ba06cc1ab0416036c06c800d0cc2197c331816d1a4234141038d1504220a04680860103de170439b856f0e8633cc3ca84271a32347425383f303fd08460b680d91a423464221872e840f03640b68d21087a34620b6c0d902da081c72684411cad081e06c816d1cae111c734820704e238d2103c6610cbe036473486010b82395c06d8df50416198c6ee87a90ade1d0c6a38795084e39841f984ab03ff14d428a843a82db0364222834b0cc2197c33186650fce35ac0b685350a4e36320fec6630cca051a06dc0d901b607f4103826503fe06aa06dc1fd01b5082e06c800d1c3e342c70c8205888a06aa0fec1fd01b206ac223844f1cad) (ReplayFast.packedGroup 6 0x171c782801705e6023a07bc0f701ae076478040f783ea3c0a079c0e51dfa081488b40e583be073477f40a9812a4002018d18f006101be0a684808073003c07240018a560004008401d9d2a407406b9016800314ac00084c5005d000601c80a9082e01bc02c81eb151604e429581270a52007400040a980de049c3808039082e14ac275827304e205f4240810b018202a412d8077084100e62958039045601be093852b003a053c4f6852900030004079808d0432015602a806f07060272000c01d0a56105c294800122e603dc42f803280030e2400090a3214a077c01d8179125e3b220bcc3890002429a0a7c52b005d049e295800e803b14ac00e40f187c2080c14f401d803a00ca072c32d01e101260bd81850539009e0138049006502b698b817c8093009c0244077a23e00ec89240278a5e0e1c01080270d7e01dc8cc85ff0c9602040a385bb183a02c408881268103020480440778a5e0e1c01080770aae0e7422b87bb05de05f40bf40959d1600ec80140778a5e0e1c0108027028e02048048077200202542c38500812b077c80140778a5e00840a38387004e0204804841f0aaa400c2c38501040a3a2c03b801481030204800900301ae07647458291200d02060d89002804f009c01080ad071901fe0408d8e804f048c2ab839d037605e403f86bf03aa053c07282ef07ce0e1c13a8095004d053e03f8dc706f61eec23c84b70aca07cc324819505da497c0f340e58246155c1ce814f037502561c5809505da188c37b8609004502b6091852f01ca070c294855325960e7418680ac81cb14a4072837b030d07e60fc90b7217e035c76941f983f208140ec8ed483f33b3c03490b881cb048c297802103f20c3496580e483f307e427e847502d611ba0fcc52f03870084072416180d2076424b4119a0be05ac853403582c214242cb867d082a10742f68e41049600d40e180450236046475a828b04b24ae20e1c6a116f9002e005852b001614bc5ef400b8022105c00581c30071002e0fe81f90b06002a0fec1f906e214ac95741f98a5e002c20b802e83eb081489540738a6a1aec29a80730d3906ae21781aa83bf10f40d541d9888606aa0e6c44b035506d622481aa836310fc0d541ad886206aa0d1c53b0aed067e29d916280631524018419d88da00c20c2c569006105ee2b5803082b7157c01841538aa200c20a8c54d006105362798030827f1a7c0184137885a18e2048c0410121049e03f837681e7156495a40e981e603a2090c69b2149037e06f81aa823f4c5c289853280030004412410b8002339a07ac001127d03c6000848681df000437140e580020d32054c00102f5028e0008ca6813f0004612409d80022802037c00119a901860008cf080b700045e8405580022da2027c00119210126000802f027e225201cc001148d00ce0008a68805f000497a4023800233b2008c0011129003e2f08001823e027c007858f0ff21d6c0008126801f047c2c7800100aa008409b80ef043d000600083af0685000601c8055001e00cc99d85890072003c0178229004201541dd855900c22274037821d11ba008c0008271009200cc115826f01ca128424e8511096e015401c8011129215dc0ec8120802306ac027800f00aa047c2a3809d134a26444fc83a90309000601c8055001e00cc011802f04564cec1148689000238ec02d84d101e242a48bc82bd00223c0c440851102e2080202dc001005e08ac01c800f0046015401981ab009e016c3f791230a7e144407a830d0345016e01c800f005e008402a83bb0ab222741d6802304561a1412881ad24a90006000802f0456067a000c039001e00bc114802100aa0eec030803304564cec10e805b0002103c12d8685036a4952030c03900aa003c01985872675016e12d800f00aa1a24380805b0c0100be030802f0072003c02a8033009e089c051818b0575028e0278055004202a2017c03900c2003c02a8021124600bc05183bb00dd028e01c800f0ab21a2420c80a3029a042a017c00f00c2248c344802f0146042c01c8559083205362c384a0805f00e4007802100aa0eec030811f009e0944342858f0fee00cc01781b102a600c40a681850c6a175c28e80a8805f00e4007802100aa018408f804f006606142eb866d005e02a623989f8805f00e42ac80a9001e1a24085802100aa00cc08f8061009e1a1412881cd02a206142eb837302b606748c4802f0b1e1fdc01181ab0a3a00c42b085190b661d0458985e50b0e0b1413d8289013a0a4a0c2c0230309073600781b5804606b61d28185830a015408f804f1615067602a8039001e09443428033023e4a6c70d836b02b64a0446d83c2829b013c0ce858f0fee0084027866d0a3a1752054c5890072003c02a80332675018601c800f00aa00cc34480610b1214da02ac0a9035a3bc40a68039001e008c010835500a906b6054804f178106764218c9a8317088c66c41838746029427d417389da00c2054c14d0072003c01180210152105c1048221046200040918da900a90536265822f1c15049e01c80210d12049a08fc00f0b1e1fe43ad817300720084344814d023e3bc20b9c00f02e600e400e857082e70dec27c403983be05cc0d6803910ba2e7a01cc039036a08bc010838c829f24e40134137809e3382093c14d023f163410c40ef809e1a244fa821906da)))) (q (q (ReplayFast.packedGroup 6 0x68402880bb119625ac6ec402d8316029c1204025801e14b42fe807280330c2c57b800f0d2616bc08d4003a14e000c780817113d605148034003801e003401080190232401c02690a7262e0c344cf80c501863e2c87f80250a5e4dc48e781470222155c844802d07460f0c14d9111000643c2012c0190232401c0128a35262d009600780210032046480380010a5a051c01291a90d521aac22b4025801e008400c8119200e01344cf90ff061a3e2c98b80dd00024dc4080852d20be0194133827307d2005c866911b224207bc2b782d100820fbc0d5813102490066006800f0042429c036900700f6000433f852d00320c340f281e91f16133c08b869d04ce09cc13c8025002d01ee007807b004201b480381d1061a14cc9b781b709ae259203dc00f001a0744010806d214e14bc18681b700b901b6087937100021f4c061931680d7003c06f85ed0d3604841e8803b2145013e297800e80930034553404582ae01fa01cc00d17d600846498ac9071a01b45cf40358a5a003a019c37f001d009e006838d006900360078387001e01140068027013a012403580210d7a051c8d485ff071a00cc4e789f513fa26045018615014e19c42c8831512a63594800863f083e138c01c4033801e1af4013800d235217fc022806b00f632246668b5903ca013c18a8033039a2c3a03dc00d05fe029c306800d004201241c685070f661d8403580450551013e03580990b0101160078a55008a05545e04045801e0084024800d028e01140449007009e29540568d6500d60bf43af87110eee034c03d90010a0e185420f80b10072294203dc1cd00f5034e035800d19120b6c0f280b9839a00ca027c00f0092008400681470112359452a802700d6013c6404089801e29540068049037d011601380450c420bac0fd4045801e134c04484931b4212541b880490d02425405c859f1b1612cc0d381fb01a616bc20980450d9e1bf406d40d383f6012400680bb1196064438a80d281b70124010800d01a616d42d78085027a04cc4a940d38092008400680bb1196052c2308133010a254a05cc00f212a1af413c886d04d5022600786bd1b26022477840b1839e01aa056c06b004200344ca89f5139e0c5c053838d1c9d027e33886731941012e2ff800e8093003c1ce86bd07d60c2400780490d7a0e741f5800d013e012c07c9317144e09e48d4402b844a00aa04fc00f0092009c35e8c1d073a0f941f582e70042003445691a90bfe107c04f4049801e15741ce86bd07d60f94010800d004e115c8d48261009204fc2cf893906a2128c0dd8d3b06c1012600780b10d7a30746f9800d004e14cc33f839d0aba0f941f582e70172074c056819f009102e62ae839d004200340dd81a9238102b600786bd07ca074c0c983f0813f0cec05b409d9be6003a044c00f233217fc721406b80d60034013853280f707940bb406b801e008433f91990e79015674582052005009686687b121fd006603d8ada801b003c1c3800f0d7a364c007800d00320a44000817d0a1a144429784d306e236840b392b8803301540358019004a0274509812b12a50096007805500d614bc0008a2114a629745098a6b12a50066007805500d6009452a809d0032022204ec001001a14448038d65200607cc10280bf1d15022663889f4804b003c006851100aa01ac01285ff082e0204504812b04890096007806b000237cc02a852f004a02244b38ae9159e0794045c1ad2149022630a8b5913ea29ac64e40258c2a333200cc12b0c2a2b8a006c00f00aa01ac04586930bfa006404486a5013a009403e804d00190276007808b0d264662044c00f0116006413c869b0da50096007852f00020a6200cc00f01161a6c29780010032022426983710ab2009495c4089801e022c34d80b68033003c035805500320004044859f03e50226007806b00aa1af4045869b1b2617fc1c285fd0a1e02e4297809d061e3b6c04480b6813b28540fd408b801e01540359095070e37cc701864d0c96027404f81fb0b1616dc28991fb070a02e4045409f801e14bc000830f013e4c5c051409f801e14bc000809f01470a6403e409f801e027c1ea8e030c920d7a04fc00f013a380c325864d1be60e1c84a805500d60c0428985b701720e14065409d801e0e1c25c4055801e0e1c02a408d81a606c478a406f80de01a40da81d91e1901be0378f1103be3c5a03ad14900763c72037c1cd040a44f202ac00f0ab60e7435e8055078e1a7202ac00f0d7a1a6c02a934880c3447c89681df2249016e8b980b680ab003c02a855b0d7a194c2898c1d01590156007855b073a1af447380550d36307400a817c80ab003c2ad839d0d7a0f1c701405381ee004c77f400b8016004e07b80132245002e7818eff001603da027c00f17721c9462f80750073036c6c54035804201740a38fce806704bc0e2402f801e00d428d4023801e19f42fc8e40802701a489040118bfa003e01082190072009c00780010a6d003e017801100a6008c04f800f013a013c00984ad00b5004e0518033002605a401180db1726056c3604023806601840b480210432003c04e804f01ea028c011805500b608dc987874f0eb2457c0378e63021501be0a6859700de05d4209819d067101560b480e7001e008410c885f011a0152051c05b001e028c0278021043203bc6df41278b86) (q (ReplayFast.packedGroup 6 0xeac057804280630034030802701a6185404886130062039a030c00d0a660016000800d01620014497829101450016001800500c2448c0da80e280c307640ef9061215244740b5851101010016001808501620c34133827904e6005c05e80e300ce018484b90a31eba423c00a80050e9642aa033c30d20b23d0c8269037002a00143a5906280c3000c253830d02d6019c87d8f852002432400293170e960182033c1c70a2200547fa8fdd00ce1d2c8fd933d0275038e82d9117214a14440b59002817b077c7c390fd219612140ff40b180424ae457b80b7000200345ef40a589a61d52050c0a1016202945b540b199c20034055807319ae07a465480b1029200c600080308163000401081470d6a3f3a055ccd709a649840014031801a00842ae8030814b06b40ab905a814301cc04280a1001a33440008ca116be268c5e440a180e602140068c8d00420284664826d15bd028601080a715d204bc1368e4f062a2d4204dc3150756479c7bb81dd0491021626580ff0022024c35586a9001a02f404d80a1014a02140f085110381021604d80bd001a02842ee92db0109028607f801101261aac354802101421774068813507c608ec143892f015502860088ebd01c645e405080b1021e0b942f240e381fe00440498ebd0d561aa40628e750a2202ac08a409b817a03fc00880930042038c25e80fd0222026c73a8af7022d04560a980a0822312f407f80110126008408888cb26be00544d08af70142093c0a94111897a03fc00880930bde0c3403740a18022008414282870496028207ec0ff0022024c35586a9014a078493583f912e20702071c0bd001a03fc00880930d520084018800d0006177405e80ff0022024c35586a90042034422b8285050e092c1de40d181fa02c205ec0430022003401080d101c6009c05e8039014e464c56789db16222d0a071c00306e2000495740d180ba42a40ec90a4817b02f406940c7801a14ca05ec9f516b232746108ce0804f00840008026810b03fc00880930d5236840108f5f0062265c05e4043801a1f346694031814a0f340d98182804b00840a3805d1f9d0036012800d0062013c0108188801b013c0108031008611743d386b5001a00d4042801701a2031c2e6905702ce418a068c0d120b5021618680210df6096412f8085058a2512068c16b2149031e3d381ad0b9a05ac1fe80f480870034010804f0062051c7ff80811f56128c8018fcf038e031c186827304f2099c0048fdd1fea005c07187e303de010c80540c78042013c018814700a90036010804f006200340a380811f56019c02ac0550b0e000a033c30d001209cc13c82671fba3fd40338016801b1ad422e83ab001a04b40774031804a00d401880d1018e0444010801925710446018858700a5031e01880c681f3447488b80d71df9031e2c380b681870c340278291018d00c60618031061a013c1488015000647ec88781d92226012c063c041083d030e01a8025061a155c02780210062005406280f9007a0e8c09281551106056414d4025809e0092018c587061a155c0278035004205a498b93711a76030c0638111022a00f40d18e79006105a618681a1061a036c01a81b7059e0c6423e82dc82cf128c3f1405180a20c3425f4165a22e005477f415b80420602044c089095202b20acc8cb0057012c110802a826b03fc0088b30811b012c09a407582b2023403a41599e1e450c06b913a812f298c0b18c68801b0034267400f812e003a06cc0d9001d0556006829681d700340754153801a11420a7c5a9001d034600680d0829b137c007414b849a003a0a2c00d08ed0506006827e81ab003406a413d801a059205ec0bd001d04e6260800e8267003497f405d801a0172098c00d10ad04ae3d6800e824b003450b4121801a06e208dc00d250104664c3800e821f0034404410b8d76003a084c681001d040633f800e81ff19f400740f5801a2fda077c00d17d5039e0068be281bf00344ac40dd801a0f0a06dc00d077d034e0068c128163003418840ad801a2aaa04ec00d163d026634d800e81271a740074091801a28e203dc00d162d01ce0068c2680cb0034607404d8d2e003a00ec003003a3fe4032901d009a098c1378feb1fc20b440f7830d00122c643a2901680cb1404007401d800609d413b801c809b003c001869b003900e601c89ce808b003c001837f0042022443f8073008a403c832816b21590116007800d00ca003c001837f0042051c0918045000601ec0a98089009a419404881af085642b401e816f1e15024601080890006051c022812300f6013483281410336422c0e5810901261c5c383881302b101ee2988a7900f6204a022c021008a2b6a044c00d0b62492a022c00d001e0224001837f008a148c5394089801e0034001804507560dfc925407b801a2fac1d58a78808b003c296807b00890136007837f10fd0116007800d0006051c026837f0d3601140eb923100ae09d4186826f04c600540448091203a40540d89016812304b418d845c81133ecc8288f4720764114835812d03de029c07f4045801e000c0a3804d06fe403c096845d008a256a03dc00f00060dfc0cd8073030e4194856816f02d63c2c8078275061a09bc24d9317220a3e4c867874b012244e2039c00f001a0196001837f077d0136007800306fe29e40228abc8083) (ReplayFast.packedGroup 6 0x1d6c3b2877d06664ccc67e40038132000a004c00903b201a474840099d2e081480c40078066000a002c003013201bc03a400380160014001810b027229140108003000a013c0858139000e25940044007800a000c08581390256053400382670186003c1b487eb0019003e1868035004201b40e881b6801b0014001804f021604ac09c814d04ce09e4084802106d20ae40f680050006042c09c812b009e006c0168012800f001c00680a7080a0014001810b027204ac060818b00ee3c12006c17d001a000c08580050256002c003813900420e8423d803502160084007809714a629942c8812f145a12940c78758801f00d404f85db006a04bc30a8c9d09c206b41c78502801b002c0028003021604e446c400b800a000c08581390042002c00780098006001c0858005001a00d42aa8009009e04e401081470212103480080bb00aa0a440284009804200140278147021604e40a680a7106a0254186827904e6099c0048016801b000c0028007021604e400680a703c631a2006c003000a042c09c804f083e00840a389652001002e00380050006042c09c800d014e0044716800a8023013c08580c3083e05f40b1400d8006042c002812b0182001c09c804f006a062c71e8163083e447c0f18c6518ae06b489240078006013c00380390006042c002812b009e04e406082411c7a002e0b184ca800f000c0858005009e04e45264003800600141288011000e1a5422c4007800a000c1288011001622040be800702660032003c005004203240af8006801b0014084869506d5002e001800b001a001401080bf0032000409586a1006d0066008830d000a036414181168017002c001805d004e03ec26d80cd001a00146de881b029e00e2005c003004e002a006c89b04b2008a005c005004202fc299800d000f106c01b4003800a008400580010006001c186827301b21aa4355803d004d001e00380191d16002c764852720e100660058005000600040108d3b1ae20164014815d129a0d8c0ed80dc8007001c002802100063bfc00c80d91e06014c35486ab0362134c0938efd1d9203ac24a811700f206f200cc00700063b6477f806302fa002c0008021009a00940a391cf003202dc03584d30bba0dc40b1829b01a2023c06e8eed1de63c1477d80ed095e07242ef4025800e000c745804d1db205f400580010042012c01880a502c600940158261021a3bcc77682a5141e04bc646402b8006002c002827d01aa04cc2fa40258006001c012827d028a1082012c00700063b64005800100420984779810d1dda0a94528812f1425000e018800b004a196401d803f04f20c340028267002e4cbc107815f0012046c06e80150bba00ac0178002807f0014084802100da126201dc00b061a0004002802101b21aa43558031007e045a012c00b061a00040028021004a127c9b8803b01b2045c018403b80160004186804b0076107c1488041006100ee005830d000a009400b80010042127c9b88279001200c401590fd21f6077c00184d30bba45bc06781028057066c1868005069200ec86590c91ece077c02380b3000643142698143005500ee168830d0a2a00141a484330e764af405a8f871f0a077c3c9800302da3e3a004c00506923fd4004805f1fb900c6013800a804b097c133800b061a0004002802101b21a8429285b902524dc408b8a3b0049001e038800b0002001401080310076081406b8003008605bc0b8800720b203e4054815f009a051c269800b000206940ad81e90281001e293800700e2008495c801901c1010e0038071004201ac85480190a4e4ae2018c00b0a4e395482d402fa1f6077c87e402b800a0424078401ba0b240040b590a28027418c805816b2155003632986a302fa03a42b3400b80260034005807319d207a4045400b801a004c299800b0036134c00183b501ce090c364401b882e0a6451a807d262e016a009c00b0182114c0258367224a035c0ec81b11e0a000c148911e801b325c6548ca101ea027c0f48ca50c3a20f45d3400b800a008414c818d027e00da002c87f00361454002804b001a002c2cb85b70026160c2994013800a012c005802b00460964029400b800a00ac115804b001a00c400580130bba00ba009c0f7000603940098164801700c400d8515001a14cc002802b0456012c0628a4901a2000c00580f28063006c28a800d005628d46bf402b800a012c44d8ea100c1006e002801b01ea00ac44d8066805f0344524402b800a08ac0a0801b800a012c00d85970b6e226c07f802b005e1444720906120120964285402b800a006c44d82210096052c2cb84830d561aa4350800d0042031c01388ad0106065c0468113023a06ea00dc00d0042006c650800119d232345af8ae9010e334200dc03119520014025800d00020404015809301561aa43558da1011a006c0218067010202141788255020a177407b83ca810b0a140a282d2810345e412c874b05a5019e002804b000200ac030c5bf1342032c12980c50029010e002804b045607dc06540318ce200c40108005000200340218b3b150e09b45a940438756010c01080af15b5010e025809a80630014025802116862b3c018861d194900c618a83ab1eae1b9c0ee82fa800b00340218b53008600c400281e90afa1f242d3802116762a1c5ac80a71c8d010e01880a10cea))) (q (ReplayFast.packedGroup 4 0x260008007001e00140108adb001a188400484f508ce2bc402e80118cea34ca004c001000a008456d800903e234ec0229307159a02b455d81e903c642c2007c005004204dc007400983e20022007c00115b6051c7e881e903ca037a006c02105ee00160068005000e0272006c00f001a00140038b431b6a2c22007c0050002001c59d400d801a003c0f488b1000a001c584400f806a00140038b52801b00140038b6a800b000400280ef062a393c2028141023204c2004c4d30039001600080050012003410d8c81006a31da006c001000a324a004c001236a1d643b18157186233f45d14005a36a1d7c3bb877b0eb2457c18a8e331c9e001401a80090dbe335a004c1e901722eda002c6df195100060038005000200342bc8bde800b00342bc8001053228d40a88173000a005408f4005800200342bc829910fe28d400180050a2205cc0a88513002a003c0048056801f07e40cc8161020d0036006804f027900360278001192e00340278bb90002008466b8adb001e004409180a280230bf43ac915f25c5003e000850d0a1212cc957848d07b9003602785bd009e493c006806513a201ea006c001053205cc0a88a35065a036c66b86730d72203c40a875b0efa007c1e7812302d6144c001887f002a419c0b0906480170c544078811102a) (q (ReplayFast.packedGroup 2 0x24007815700fe2bc2007c00f006a2b3a007cadb001e07a4024400f95b600240088af08013001c5434005800a001c0108a87000200840028ac9001200d40108007000a2bac0448af114f6003c0ab91d70f56457c3b186b706a6186c11e8912801f002401a8021000a2b3a004c00500120084006c0070111) (ReplayFast.packedGroup 1 0x600840038001000a00240978c9300020024002812f01de003459d800b237d00360008009000a04bc0904009801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35870 : (runProg 6 (evenMask 217) (s35870,get4 s35870 0) p35870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7129 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5054 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6456 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4300 u117 117),(R Z7302 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1019 84),Z5321,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1928,(R (R Z5771 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u121 Z3048 121),(R Z6733 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R Z4610 u56 56) u120 120),(R Z7695 u28 28),Z387⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5424 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5974,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3417,(R Z6843 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z615,(R (R Z4963 u56 56) u120 120),Z615,Z615⟩,⟨(R u84 Z1431 84),(R Z5519 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6188,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3616,Z6990,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4056,(R Z7173 u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z894 84),(R (R Z5219 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u100 100),(R Z5648 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2838,Z6516,Z2838,Z2838⟩⟩,⟨⟨Z291,(R (R Z4375 u93 93) u100 100),(R (R Z7444 u28 28) u80 80),Z291⟩,⟨(R (R Z1075 u93 93) u117 117),Z5346,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1976 u118 118),(R (R Z5808 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3195 126),Z6751,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,(R (R Z4683 u56 56) u120 120),(R (R Z7749 u28 28) u99 99),Z436⟩,⟨(R u121 Z1265 121),Z5441,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6010,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3456,Z6885,Z3456,Z3456⟩⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5549 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,Z7030,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R Z7217 u28 28),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z5256 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z5693 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6580,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4442,(R Z7482 u80 80),(R u71 Z319 71)⟩,⟨Z1119,Z5375,Z1119,Z1119⟩,⟨Z2035,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2035,Z2035⟩,⟨(R (R Z3315 u120 120) u127 127),Z6774,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z486,(R (R (R Z4726 u56 56) u120 120) u127 127),Z7806,Z486⟩,⟨Z1337,(R Z5477 u117 117),Z1337,Z1337⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6072,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3505,Z6906,Z3505,Z3505⟩⟩,⟨⟨(R Z704 u80 80),(R Z5008 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2613,(R Z6320 u80 80),Z2613,Z2613⟩,⟨Z3738,Z7059,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4243 u56 56) u120 120),(R Z7255 u28 28),Z88⟩,⟨(R u84 Z1003 84),(R Z5299 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1893,(R Z5734 u117 117),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6654,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4510 u100 100) u127 127),(R Z7596 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5404 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R Z6808 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),Z4946,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1375,(R Z5502 u127 127),Z1375,Z1375⟩,⟨(R u111 Z2429 111),Z6128,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3570,(R (R Z6939 u80 80) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z765 12),Z5031,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1653 u80 80),Z5601,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2660 u99 99),Z6394,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3803,Z7090,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7135 u28 28),(R u1 Z12 1)⟩,⟨Z864,Z5197,Z864,Z864⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨Z2735,Z6472,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4311 u127 127),(R Z7357 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5326 u127 127),Z1023,Z1023⟩,⟨(R u54 Z1943 54),(R (R Z5776 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R Z7717 u99 99),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2164 108),Z5984,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3427,(R Z6849 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4968 u93 93),Z625,Z625⟩,⟨(R Z1443 u76 76),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u111 (R u108 Z2486 108) 111),Z6200,(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩,⟨Z3632,(R Z6995 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4060,(R Z7191 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5229 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1764 u100 100),(R Z5652 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z295,(R Z4391 u93 93),(R (R Z7451 u28 28) u80 80),Z295⟩,⟨(R u54 Z1080 54),Z5350,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1987 7),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),Z6755,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z450,(R Z4696 u117 117),(R Z7757 u28 28),Z450⟩,⟨(R u121 Z1277 121),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2269 108),Z6028,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3471,Z6889,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4987 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R (R Z5558 u93 93) u127 127),Z1557,Z1557⟩,⟨Z2576,(R Z6268 u99 99),Z2576,Z2576⟩,⟨Z3696,Z7042,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4110 u56 56) u120 120),Z7226,(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R Z5265 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1830,Z1830⟩,⟨(R u121 Z2954 121),(R Z6602 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4462,(R Z7523 u28 28),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R (R Z5379 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2053 u56 56),Z5838,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3320,(R (R Z6783 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z490 u76 76),Z4924,(R Z7825 u99 99),(R Z490 u76 76)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨Z2346,Z6084,Z2346,Z2346⟩,⟨Z3521,Z6915,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1606,Z1606⟩,⟨Z2626,(R Z6344 u80 80),Z2626,Z2626⟩,⟨Z3759,(R Z7069 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4266 u100 100),(R Z7265 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5308 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1898,(R (R Z5740 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u57 Z3019 57),Z6682,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4540 u117 117),Z7625,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z5409 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨Z545,Z4950,Z545,Z545⟩,⟨Z1388,(R (R Z5506 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u111 Z2438 111),Z6140,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3589,Z6954,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z777 12),Z5037,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1657 u80 80),Z5611,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2664 u99 99),Z6408,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3823,(R Z7100 u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7143,(R u1 Z16 1)⟩,⟨Z882,(R Z5204 u117 117),Z882,Z882⟩,⟨Z1743,(R Z5639 u117 117),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6492,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z268,Z4331,(R Z7412 u80 80),Z268⟩,⟨Z1044,(R Z5333 u93 93),Z1044,Z1044⟩,⟨Z1957,(R (R Z5786 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6741 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4637 u56 56) u120 120),(R Z7736 u28 28),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),Z5433,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2177 108),(R Z5992 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3437,Z6861,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R Z4973 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5534 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7003,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4074 u100 100),(R Z7197 u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z5235 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,(R (R Z5662 u100 100) u127 127),Z1773,Z1773⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6544 u28 28) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7463 u80 80),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2007 71),Z5821,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),Z6759,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7769 u99 99),Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5460 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6040,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩,⟨⟨Z686,(R Z4993 u100 100),Z686,Z686⟩,⟨Z1566,(R (R Z5562 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2590,Z6292,Z2590,Z2590⟩,⟨Z3713,Z7047,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4195,Z7243,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R Z5274 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1842 u44 44),(R (R Z5707 u100 100) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2958 121),Z6622,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u100 100),(R Z7551 u99 99),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5391,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R (R Z5844 u56 56) u120 120),Z2071,Z2071⟩,⟨Z3325,(R Z6787 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z496 12),(R Z4933 u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1361,Z5489,Z1361,Z1361⟩,⟨(R u126 Z2384 126),Z6108,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z6921,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z6360,Z2634,Z2634⟩,⟨Z3764,(R Z7073 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4276,(R Z7277 u99 99),Z141⟩,⟨(R u84 Z1011 84),(R Z5313 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,⟨(R u57 Z3029 57),Z6712,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4559,(R Z7647 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z6824,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z557 12),(R Z4954 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1392,(R Z5511 u93 93),Z1392,Z1392⟩,⟨(R (R u111 Z2450 111) u127 127),Z6152,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3595,(R Z6964 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5619,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R Z6424 u99 99),Z2669,Z2669⟩,⟨Z3837,Z7112,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3939,(R Z7156 u99 99),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R Z5210 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1756,(R Z5643 u117 117),Z1756,Z1756⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6506 u99 99),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z287,(R (R Z4359 u56 56) u120 120),(R Z7435 u80 80),Z287⟩,⟨Z1050,Z5341,Z1050,Z1050⟩,⟨(R Z1971 u118 118),Z5802,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u108 Z3116 108),Z6747,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4663 u56 56) u120 120),(R Z7742 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),Z5437,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2209,(R Z6002 u99 99),Z2209,Z2209⟩,⟨Z3446,(R Z6868 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4978 u93 93) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5541 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),(R Z6236 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7020 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R Z7208 u99 99),(R u1 Z36 1)⟩,⟨Z910,(R (R Z5244 u56 56) u120 120),Z910,Z910⟩,⟨Z1790,(R Z5680 u100 100),Z1790,Z1790⟩,⟨(R u57 Z2941 57),(R Z6562 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4416 u93 93),(R (R Z7472 u80 80) u99 99),(R u7 Z314 7)⟩,⟨Z1108,(R (R Z5370 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5827 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6769 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4720 u117 117) u127 127),Z7790,Z476⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6056,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3498,Z6899,Z3498,Z3498⟩⟩,⟨⟨(R Z700 u80 80),(R Z5000 u100 100),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1584,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1584,Z1584⟩,⟨(R Z2608 u118 118),(R Z6308 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3722,(R Z7053 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4219,(R Z7249 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z5291 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1882,(R (R Z5722 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u121 Z2962 121),(R Z6636 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4490 u100 100),(R (R Z7590 u28 28) u99 99),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R (R Z5854 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3333,(R Z6796 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z519,Z4939,Z519,Z519⟩,⟨(R Z1365 u28 28),(R (R Z5496 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),Z6118,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5025 u117 117),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1639,(R Z5591 u100 100),Z1639,Z1639⟩,⟨Z2643,(R Z6376 u99 99),Z2643,Z2643⟩,⟨Z3789,(R Z7080 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4286,(R (R Z7297 u28 28) u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1015 84),Z5317,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1923 u117 117),Z5761,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),(R Z6716 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4579 u56 56) u120 120),Z7687,(R u71 Z366 71)⟩,⟨Z1182,(R Z5420 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z6834,Z3385,Z3385⟩⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨Z1424,(R Z5515 u93 93),Z1424,Z1424⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3611,Z6976,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R Z5046 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5624 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z6442,Z2694,Z2694⟩,⟨Z3859,Z7123,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R Z7130 u28 28) u99 99),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u99 99),(R Z5631 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2722 54),Z6460,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4302 u56 56) u120 120),(R Z7322 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1020 84),Z5322,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1931,(R Z5773 u127 127),Z1931,Z1931⟩,⟨(R u121 Z3058 121),Z6734,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4611 u56 56) u120 120),(R Z7696 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),(R Z5425 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5976,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3422,(R Z6846 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z4965 u127 127),Z620,Z620⟩,⟨Z1433,(R (R Z5520 u93 93) u127 127),Z1433,Z1433⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6192,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩,⟨Z3618,Z6991,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4057,(R Z7178 u28 28),(R u65 Z25 65)⟩,⟨Z897,(R Z5221 u127 127),Z897,Z897⟩,⟨(R Z1761 u100 100),(R (R Z5649 u117 117) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2839,Z6528,Z2839,Z2839⟩⟩,⟨⟨Z292,(R Z4383 u93 93),(R (R Z7445 u28 28) u80 80),Z292⟩,⟨Z1076,Z5347,Z1076,Z1076⟩,⟨Z1977,(R Z5810 u127 127),Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6752,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,(R (R Z4684 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),Z440⟩,⟨(R u121 Z1270 121),(R Z5442 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6012,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3458,(R Z6886 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R u126 Z1546 126),(R (R Z5550 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R Z6256 u28 28),Z2560,Z2560⟩,⟨Z3689,Z7036,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4102,(R Z7220 u99 99),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z5257 u100 100) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1824,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1824,Z1824⟩,⟨(R u121 Z2950 121),Z6584,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R Z7491 u28 28),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),Z5376,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,(R (R Z5835 u56 56) u120 120),Z2041,Z2041⟩,⟨Z3317,(R Z6779 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4727 u56 56) u120 120) u127 127),Z7810,(R Z487 u76 76)⟩,⟨Z1338,(R (R Z5478 u56 56) u120 120),Z1338,Z1338⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6076 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R Z6907 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z705,(R (R Z5009 u56 56) u120 120),Z705,Z705⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5575 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2619,(R (R Z6324 u80 80) u99 99),Z2619,Z2619⟩,⟨Z3741,(R Z7061 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4244 u56 56) u120 120),(R Z7256 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5737 u127 127),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6656,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4519,Z7610,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z5405 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5862 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6810,Z3352,Z3352⟩⟩,⟨⟨(R Z541 u76 76),Z4947,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1384,Z1384⟩,⟨(R u111 Z2431 111),(R Z6130 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3572,(R Z6940 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5033 u56 56) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1654,(R (R Z5605 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2661,Z6396,Z2661,Z2661⟩,⟨Z3806,Z7094,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7136 u28 28),(R u1 Z13 1)⟩,⟨Z869,Z5198,Z869,Z869⟩,⟨Z1729,(R (R Z5635 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2745 u61 61),Z6476,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4318,Z7365,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5327 u93 93),Z1025,Z1025⟩,⟨(R Z1946 u46 46),(R Z5778 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4627,Z7732,(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R Z5429 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2166 108),Z5986,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3428,Z6851,Z3428,Z3428⟩⟩,⟨⟨Z626,(R Z4969 u93 93),Z626,Z626⟩,⟨Z1458,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1458,Z1458⟩,⟨(R u111 Z2488 111),Z6204,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3633,(R Z6996 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4067 u93 93),(R (R Z7192 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R (R Z5231 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,(R Z5657 u100 100),Z1767,Z1767⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6538 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4392 u93 93),(R (R Z7452 u28 28) u80 80),Z296⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5816 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),Z6756,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4699 u56 56) u120 120),(R Z7761 u28 28),(R u12 Z452 12)⟩,⟨(R Z1282 u93 93),(R (R Z5453 u100 100) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2271 108),Z6030,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3472,Z6890,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4988 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z5559 u93 93),Z1560,Z1560⟩,⟨(R u54 Z2579 54),Z6272,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3707,(R Z7043 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4111 u56 56) u120 120),(R Z7228 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5266,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R (R Z5703 u100 100) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z6604 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R (R Z7524 u28 28) u99 99),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z5380,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2054 u56 56),(R Z5839 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3321,(R Z6784 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z491,(R Z4925 u100 100),(R Z7832 u99 99),Z491⟩,⟨Z1355,Z5483,Z1355,Z1355⟩,⟨(R u126 Z2377 126),Z6094,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z6916,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z5016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5580 u93 93) u127 127),Z1614,Z1614⟩,⟨Z2629,(R Z6348 u80 80),Z2629,Z2629⟩,⟨Z3760,(R Z7070 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4272,Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,(R (R Z5744 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u57 Z3020 57),Z6684,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4542 u56 56) u120 120),Z7632,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5868 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z6817,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z547 12),(R Z4951 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1389,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1389,Z1389⟩,⟨(R u111 Z2440 111),(R Z6142 u99 99),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3591,Z6959,Z3591,Z3591⟩⟩,⟨⟨Z782,(R Z5038 u117 117),Z782,Z782⟩,⟨(R Z1658 u80 80),(R (R Z5614 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2665 u99 99),(R Z6412 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3830,Z7102,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R Z7145 u99 99),(R u1 Z17 1)⟩,⟨Z884,(R (R Z5205 u56 56) u120 120),Z884,Z884⟩,⟨Z1744,(R (R Z5640 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6494 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z269,Z4338,(R (R Z7413 u28 28) u80 80),Z269⟩,⟨Z1046,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1046,Z1046⟩,⟨Z1961,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1961,Z1961⟩,⟨(R u108 Z3105 108),Z6742,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4646 u127 127),(R Z7739 u28 28),(R u65 Z421 65)⟩,⟨Z1235,Z5434,Z1235,Z1235⟩,⟨Z2187,Z5996,Z2187,Z2187⟩,⟨Z3439,(R Z6863 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z647,(R (R Z4975 u93 93) u117 117),Z647,Z647⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5537 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6216,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7004,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R Z7200 u80 80),(R u65 Z33 65)⟩,⟨Z907,Z5238,Z907,Z907⟩,⟨Z1779,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1779,Z1779⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6548 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7466 u80 80),(R u7 Z305 7)⟩,⟨(R u54 Z1095 54),(R Z5361 u100 100),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5823,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6762,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z465,(R (R (R Z4711 u56 56) u117 117) u120 120),Z7771,Z465⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5461 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6044 u80 80),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3491,(R Z6894 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z695,(R Z4995 u100 100),Z695,Z695⟩,⟨Z1569,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1569,Z1569⟩,⟨Z2596,(R Z6296 u80 80),Z2596,Z2596⟩,⟨Z3715,Z7048,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,Z7246,(R u65 Z66 65)⟩,⟨Z969,(R (R Z5282 u56 56) u120 120),Z969,Z969⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6628,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4478 u100 100),(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3326,(R Z6788 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4934 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1362 u28 28),(R (R Z5491 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6112 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z6922 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R Z5020 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1633,Z1633⟩,⟨Z2635,(R Z6362 u28 28),Z2635,Z2635⟩,⟨Z3775,(R (R Z7075 u80 80) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4279,Z7285,(R u12 Z159 12)⟩,⟨(R u84 Z1012 84),Z5314,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1920 u117 117),(R (R Z5750 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3030 57),Z6713,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4567,(R Z7650 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5417 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z5954,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3380,(R Z6829 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4955,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1393,(R Z5512 u93 93),Z1393,Z1393⟩,⟨(R (R u111 Z2451 111) u127 127),Z6162,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,⟨Z3840,Z7113,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R Z7157 u99 99),(R u65 Z21 65)⟩,⟨Z889,Z5211,Z889,Z889⟩,⟨Z1757,(R (R Z5644 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2825,(R Z6508 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z288,Z4362,(R (R Z7437 u80 80) u99 99),Z288⟩,⟨(R Z1072 u117 117),Z5342,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1973 u118 118),(R Z5803 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u108 Z3117 108),Z6748,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R Z7743 u28 28),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z5438,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6004 u99 99),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3447,Z6869,Z3447,Z3447⟩⟩,⟨⟨Z652,(R Z4979 u100 100),Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5543 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6240,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7021 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,Z7210,(R u1 Z38 1)⟩,⟨Z915,(R Z5246 u127 127),Z915,Z915⟩,⟨Z1791,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1791,Z1791⟩,⟨(R u57 Z2946 57),(R Z6564 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4422 u100 100),(R (R Z7473 u80 80) u99 99),(R u7 Z315 7)⟩,⟨Z1110,(R Z5372 u127 127),Z1110,Z1110⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5828 u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u126 Z3302 126),Z6770,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z483,(R (R Z4722 u56 56) u120 120),(R Z7798 u99 99),Z483⟩,⟨Z1326,(R (R Z5470 u56 56) u120 120),Z1326,Z1326⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3500,Z6900,Z3500,Z3500⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5001 u100 100) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1585,(R Z5570 u93 93),Z1585,Z1585⟩,⟨Z2610,(R (R Z6310 u28 28) u80 80),Z2610,Z2610⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,(R (R Z7250 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),Z5292,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1883,(R Z5724 u127 127),Z1883,Z1883⟩,⟨(R u121 Z2963 121),(R Z6646 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4494 u100 100),(R Z7591 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z5400 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3337,(R Z6799 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z531,Z4943,Z531,Z531⟩,⟨(R Z1366 u28 28),(R Z5498 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2393 126),Z6120,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z6927,Z3564,Z3564⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5026 u56 56) u120 120),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1641,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1641,Z1641⟩,⟨Z2646,Z6380,Z2646,Z2646⟩,⟨Z3791,Z7084,Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z194,Z4291,(R Z7298 u80 80),Z194⟩,⟨(R u84 Z1016 84),Z5318,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1924,(R (R Z5765 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6726,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4586 u127 127),(R Z7689 u28 28),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5421 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z603,Z4960,Z603,Z603⟩,⟨(R u84 Z1425 84),(R Z5516 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z6176 u80 80),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3613,(R Z6982 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z5047 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5625,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2696 84),Z6444,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3860,Z7126,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7131 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5195,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u54 Z2723 54),Z6464,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4303 u56 56) u120 120),(R Z7333 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5323 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z6735,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,Z7700,(R u1 Z392 1)⟩,⟨Z1210,(R Z5426 u93 93),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),Z5978,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,(R Z6847 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4966 u93 93),Z621,Z621⟩,⟨(R u84 Z1435 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2482 111),(R Z6194 u28 28),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3619,(R Z6993 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,Z7179,(R u65 Z26 65)⟩,⟨Z899,(R Z5222 u93 93),Z899,Z899⟩,⟨(R Z1762 u100 100),(R (R Z5650 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2842,Z6532,Z2842,Z2842⟩⟩,⟨⟨Z293,(R Z4387 u93 93),(R (R (R Z7446 u28 28) u80 80) u99 99),Z293⟩,⟨Z1077,(R Z5348 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),Z6753,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z443 12),Z4686,(R (R Z7753 u28 28) u99 99),(R u12 Z443 12)⟩,⟨(R u121 Z1271 121),(R Z5446 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z6022,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3469,Z6887,Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),Z4985,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,(R Z5553 u93 93),Z1553,Z1553⟩,⟨(R u54 Z2567 54),Z6260,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3690,Z7037,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,Z7222,(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5262,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5696 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2951 121),Z6596,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4458 u56 56) u120 120),(R Z7502 u28 28),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),Z5377,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2048,Z2048⟩,⟨Z3318,(R Z6780 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),Z4921,Z7817,(R Z488 u76 76)⟩,⟨Z1339,(R Z5480 u127 127),Z1339,Z1339⟩,⟨(R u111 Z2334 111),Z6080,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3517,(R Z6910 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R (R Z5576 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2620,(R Z6328 u80 80),Z2620,Z2620⟩,⟨Z3756,Z7062,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4246,Z7260,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1005 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1895,Z5738,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6668,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4523,(R Z7616 u99 99),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3353,(R Z6811 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z543 u76 76),(R Z4948 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1385,(R Z5504 u117 117),Z1385,Z1385⟩,⟨(R u111 Z2432 111),(R Z6132 u28 28),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3575,(R Z6941 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z771 12),Z5034,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1655 u80 80),Z5609,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2662 u99 99),Z6400,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3811,Z7096,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R Z7138 u99 99),(R u1 Z14 1)⟩,⟨Z873,Z5200,Z873,Z873⟩,⟨Z1734,Z5636,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6486,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z247,(R Z4322 u100 100),(R Z7400 u80 80),Z247⟩,⟨Z1032,(R Z5330 u93 93),Z1032,Z1032⟩,⟨Z1951,(R (R Z5780 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6739,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4635 u117 117),(R Z7733 u28 28),(R u1 Z402 1)⟩,⟨Z1222,(R (R Z5430 u93 93) u127 127),Z1222,Z1222⟩,⟨(R u108 Z2173 108),Z5988,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3433,(R Z6856 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z629,(R Z4971 u93 93),Z629,Z629⟩,⟨Z1461,(R (R Z5530 u93 93) u100 100),Z1461,Z1461⟩,⟨(R u108 Z2497 108),(R Z6206 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3642,(R Z6999 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R Z7193 u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1768,Z1768⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6540 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z297,(R (R Z4405 u93 93) u117 117),(R Z7456 u80 80),Z297⟩,⟨(R u54 Z1083 54),(R Z5357 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1993 7),Z5817,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R Z6757 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4700 u56 56) u120 120),(R Z7762 u28 28),(R u12 Z453 12)⟩,⟨Z1288,Z5458,Z1288,Z1288⟩,⟨(R u108 Z2274 108),Z6032,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3475,(R Z6891 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨Z1562,(R Z5560 u93 93),Z1562,Z1562⟩,⟨(R Z2584 u58 58),Z6276,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,Z7044,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4118 u127 127),(R Z7238 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z5271,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z6610,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4466 u127 127),(R Z7526 u28 28),(R u71 Z326 71)⟩,⟨Z1129,(R Z5381 u127 127),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R (R Z5840 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3322,(R Z6785 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z492 u76 76),Z4927,Z7835,(R Z492 u76 76)⟩,⟨Z1358,(R (R Z5485 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u126 Z2380 126),Z6100,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z6917 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6352,Z2632,Z2632⟩,⟨Z3762,(R Z7071 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4274,(R Z7273 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1902,(R Z5746 u127 127),Z1902,Z1902⟩,⟨(R u57 Z3021 57),Z6688,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4543 u56 56) u120 120),(R Z7633 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R Z6819 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z548 12),(R Z4952 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1390,(R Z5508 u127 127),Z1390,Z1390⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z6144 u99 99),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3593,Z6960,Z3593,Z3593⟩⟩,⟨⟨Z811,(R (R Z5039 u56 56) u120 120),Z811,Z811⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2666,Z6416,Z2666,Z2666⟩,⟨Z3833,Z7106,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7147,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z5208 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z5641,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6496 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z270,Z4342,(R Z7418 u80 80),Z270⟩,⟨Z1047,(R Z5338 u93 93),Z1047,Z1047⟩,⟨Z1963,(R (R Z5793 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u108 Z3107 108),Z6743,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4654,(R Z7740 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨Z3443,(R Z6864 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4976 u56 56) u93 93) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5538 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6228,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,(R Z7016 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,Z7204,(R u65 Z34 65)⟩,⟨Z908,Z5241,Z908,Z908⟩,⟨Z1787,(R (R Z5676 u100 100) u117 117),Z1787,Z1787⟩,⟨(R u57 Z2939 57),(R Z6550 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4413 u93 93),(R Z7467 u80 80),(R u7 Z306 7)⟩,⟨Z1103,Z5367,Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z5824 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6764 u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z472,(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7777 u99 99),Z472⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5463 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6048,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3493,Z6895,Z3493,Z3493⟩⟩,⟨⟨Z696,(R (R Z4998 u100 100) u117 117),Z696,Z696⟩,⟨Z1574,(R Z5564 u93 93),Z1574,Z1574⟩,⟨Z2602,(R Z6300 u80 80),Z2602,Z2602⟩,⟨Z3716,Z7051,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,Z7247,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z5284 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,(R (R Z5714 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u121 Z2960 121),(R Z6632 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4483 u100 100),(R Z7588 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5395,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R (R Z5850 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3327,(R Z6791 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z499 12),Z4937,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1363 u28 28),(R Z5493 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),Z6114,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5023,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1634,(R (R Z5586 u93 93) u127 127),Z1634,Z1634⟩,⟨Z2637,Z6368,Z2637,Z2637⟩,⟨Z3776,(R Z7076 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4283,(R Z7295 u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),(R Z5315 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3031 57),Z6714,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R Z7651 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5418 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5956,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4956,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1421,(R Z5513 u93 93),Z1421,Z1421⟩,⟨(R (R u111 Z2452 111) u127 127),Z6164,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3609,Z6970,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5044 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),(R Z5621 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,Z6430,Z2680,Z2680⟩,⟨Z3854,(R Z7118 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3963 u56 56) u120 120),Z7165,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5216,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R Z5646 u127 127),Z1758,Z1758⟩,⟨Z2836,Z6512,Z2836,Z2836⟩⟩,⟨⟨Z289,Z4364,(R Z7439 u80 80),Z289⟩,⟨(R (R Z1073 u93 93) u117 117),Z5344,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u118 118),(R (R Z5804 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3119,(R Z6749 u80 80),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z430 65),Z4667,(R Z7746 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5439 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6006,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3452,Z6876,Z3452,Z3452⟩⟩,⟨⟨Z653,Z4980,Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5544 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,Z7025,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,Z7214,(R u1 Z39 1)⟩,⟨Z917,(R Z5249 u100 100),Z917,Z917⟩,⟨Z1819,(R (R Z5689 u100 100) u117 117),Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4424 u100 100),(R Z7477 u80 80),(R u7 Z317 7)⟩,⟨Z1113,Z5373,Z1113,Z1113⟩,⟨Z2030,(R (R Z5829 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z6771,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z484,(R (R Z4723 u56 56) u120 120),(R Z7801 u99 99),Z484⟩,⟨Z1328,(R Z5472 u127 127),Z1328,Z1328⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6062 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3501,Z6901,Z3501,Z3501⟩⟩,⟨⟨(R Z702 u80 80),Z5006,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1600 u93 93),(R (R Z5571 u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2611 u118 118),(R (R Z6312 u28 28) u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3735,Z7057,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u117 117),(R Z7251 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,(R (R Z5729 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u121 Z2964 121),(R Z6648 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z334,(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z7592 u28 28),Z334⟩,⟨(R u7 Z1146 7),(R Z5402 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5859 u117 117) u127 127),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3339,Z6801,Z3339,Z3339⟩⟩,⟨⟨Z535,Z4944,Z535,Z535⟩,⟨Z1372,(R Z5499 u117 117),Z1372,Z1372⟩,⟨(R u126 Z2394 126),Z6124,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,(R (R Z6936 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z759 12),Z5029,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1643,(R Z5596 u100 100),Z1643,Z1643⟩,⟨Z2652,Z6382,Z2652,Z2652⟩,⟨Z3795,(R Z7085 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4292,(R (R Z7300 u80 80) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z5319,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6731,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4591,(R (R Z7690 u28 28) u99 99),(R u71 Z370 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5422 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨Z3388,(R Z6840 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨Z1427,(R (R Z5517 u93 93) u117 117),Z1427,Z1427⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6180,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3614,(R Z6985 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5048 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5626,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2701 84),Z6448,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3861,Z7127,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R Z5196 u100 100),Z859,Z859⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R u54 Z2729 54),(R Z6468 u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4310 u127 127),(R Z7343 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1022 84),(R (R Z5324 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u54 Z1940 54),(R Z5775 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3060 121),Z6736,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4618 u127 127),(R Z7716 u99 99),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5980,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3425,Z6848,Z3425,Z3425⟩⟩,⟨⟨Z623,(R (R Z4967 u93 93) u100 100),Z623,Z623⟩,⟨(R u84 Z1438 84),(R (R Z5525 u93 93) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u111 (R u108 Z2485 108) 111),(R Z6196 u28 28),(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,⟨Z3620,(R (R Z6994 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4059,(R Z7190 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z5227 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1763,Z1763⟩,⟨(R Z2848 u56 56),(R Z6534 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R Z4390 u93 93),(R (R Z7448 u28 28) u80 80),Z294⟩,⟨Z1079,(R (R Z5349 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5814 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),(R Z6754 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z446,Z4688,(R Z7754 u28 28),Z446⟩,⟨(R u121 Z1276 121),(R (R Z5450 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6024,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3470,Z6888,Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4986,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1554,Z1554⟩,⟨(R u54 Z2573 54),Z6264,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3691,Z7041,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4109 u56 56) u120 120),Z7225,(R u1 Z44 1)⟩,⟨Z943,(R Z5264 u117 117),Z943,Z943⟩,⟨Z1828,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1828,Z1828⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4459 u56 56) u120 120),(R Z7512 u28 28),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R Z5378 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2052,(R Z5837 u127 127),Z2052,Z2052⟩,⟨Z3319,(R Z6782 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),(R Z4923 u93 93),(R Z7821 u99 99),(R Z489 u76 76)⟩,⟨Z1340,Z5481,Z1340,Z1340⟩,⟨(R u111 Z2336 111),Z6082,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3519,Z6912,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5577 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2623,(R Z6332 u80 80),Z2623,Z2623⟩,⟨Z3758,Z7063,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4258 u93 93),Z7263,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1897,(R Z5739 u117 117),Z1897,Z1897⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4530,(R Z7617 u99 99),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5407 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4949 u56 56) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1386,(R (R Z5505 u117 117) u127 127),Z1386,Z1386⟩,⟨(R u111 Z2434 111),Z6136,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3579,(R Z6949 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z774,Z5036,Z774,Z774⟩,⟨(R Z1656 u80 80),Z5610,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2663 u99 99),Z6404,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3821,(R Z7097 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7140,(R u1 Z15 1)⟩,⟨Z881,Z5203,Z881,Z881⟩,⟨Z1738,(R Z5637 u127 127),Z1738,Z1738⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6488,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z267,Z4330,(R (R Z7401 u28 28) u80 80),Z267⟩,⟨Z1038,(R Z5332 u93 93),Z1038,Z1038⟩,⟨Z1954,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1954,Z1954⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6740,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4636 u117 117),(R (R Z7734 u28 28) u99 99),(R u65 Z415 65)⟩,⟨(R u84 Z1225 84),(R Z5431 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2175 108),(R Z5990 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3434,Z6858,Z3434,Z3434⟩⟩,⟨⟨Z632,(R Z4972 u93 93),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,(R Z6208 u99 99),Z2507,Z2507⟩,⟨Z3644,(R Z7000 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4069,(R (R Z7195 u80 80) u99 99),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R Z5234 u93 93) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,(R Z5661 u100 100),Z1771,Z1771⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6542 u28 28) u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4408 u93 93) u117 117),(R (R Z7461 u80 80) u99 99),Z298⟩,⟨Z1088,(R (R Z5359 u100 100) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z6758,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4704,(R Z7768 u28 28),(R u12 Z456 12)⟩,⟨Z1296,Z5459,Z1296,Z1296⟩,⟨(R u108 Z2280 108),Z6036,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩,⟨⟨Z684,(R Z4990 u127 127),Z684,Z684⟩,⟨Z1563,(R Z5561 u93 93),Z1563,Z1563⟩,⟨Z2589,Z6288,Z2589,Z2589⟩,⟨Z3710,(R Z7046 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R Z7241 u99 99),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z5273 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2957 121),Z6612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4470 u100 100),Z7534,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5387 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨Z3324,(R (R Z6786 u80 80) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z493,Z4931,Z7848,Z493⟩,⟨Z1360,(R Z5487 u127 127),Z1360,Z1360⟩,⟨(R u126 Z2382 126),Z6104,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5018 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z6356,Z2633,Z2633⟩,⟨Z3763,(R (R Z7072 u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4275,(R Z7276 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1918 u117 117),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3022 57),Z6710,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4555,(R (R Z7645 u28 28) u99 99),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z5415 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z551 12),Z4953,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1391,(R (R Z5509 u93 93) u100 100),Z1391,Z1391⟩,⟨(R u111 Z2449 111),Z6148,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3594,(R Z6961 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5616 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6420,Z2668,Z2668⟩,⟨Z3835,(R Z7108 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R Z7153 u99 99),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z5209,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z5642 u127 127),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6500,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z271,(R (R Z4358 u56 56) u120 120),(R (R Z7434 u28 28) u80 80),Z271⟩,⟨Z1049,(R (R Z5339 u93 93) u127 127),Z1049,Z1049⟩,⟨Z1968,(R (R Z5799 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u108 Z3114 108),Z6746,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4662 u56 56) u120 120),(R (R Z7741 u28 28) u99 99),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5436,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z6000,Z2204,Z2204⟩,⟨Z3445,(R Z6867 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u93 93),(R Z4977 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1473 u61 61),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,(R Z7017 u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,Z4083,(R Z7205 u28 28),Z35⟩,⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨Z1788,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1788,Z1788⟩,⟨(R u57 Z2940 57),(R Z6552 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4415 u93 93),(R (R Z7469 u80 80) u99 99),(R u7 Z310 7)⟩,⟨Z1105,(R Z5369 u117 117),Z1105,Z1105⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5825 u56 56) u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6766,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z473,(R Z4716 u117 117),(R Z7780 u99 99),Z473⟩,⟨Z1317,Z5465,Z1317,Z1317⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6052,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3495,Z6896,Z3495,Z3495⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4999 u56 56) u100 100) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1577,(R (R Z5565 u93 93) u127 127),Z1577,Z1577⟩,⟨(R Z2607 u118 118),(R Z6304 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3719,Z7052,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4218,(R Z7248 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5289 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z6634 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4486 u100 100),(R Z7589 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5396 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3328,(R Z6792 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z503 12),(R Z4938 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1364 u28 28),(R Z5495 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z6116,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3551,(R Z6925 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z748 71),Z5024,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z5590 u100 100),Z1637,Z1637⟩,⟨Z2640,Z6372,Z2640,Z2640⟩,⟨Z3786,(R Z7077 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4284,(R Z7296 u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1014 84),Z5316,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1922 u117 117),(R (R Z5758 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3032 57),Z6715,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4578 u56 56) u120 120),(R Z7671 u99 99),(R u71 Z364 71)⟩,⟨Z1177,(R (R Z5419 u93 93) u100 100),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z6832 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4958,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z5514 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6168,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3610,(R Z6972 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z827 1),Z5045,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),(R (R Z5622 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6432,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3858,(R Z7121 u99 99),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,Z7166,(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z5218 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u100 100),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,Z6514,Z2837,Z2837⟩⟩,⟨⟨Z290,(R Z4366 u127 127),(R Z7442 u80 80),Z290⟩,⟨(R (R Z1074 u93 93) u117 117),Z5345,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),(R Z5806 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6750,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4682 u56 56) u120 120),(R Z7747 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5440 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2213 u44 44),Z6008,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3454,Z6884,Z3454,Z3454⟩⟩,⟨⟨Z654,Z4981,Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7026,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,Z7216,(R u1 Z40 1)⟩,⟨Z935,(R (R (R Z5255 u56 56) u100 100) u120 120),Z935,Z935⟩,⟨Z1821,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1821,Z1821⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6576 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R Z7481 u80 80),(R u71 Z318 71)⟩,⟨Z1114,Z5374,Z1114,Z1114⟩,⟨Z2031,(R Z5831 u127 127),Z2031,Z2031⟩,⟨(R u126 Z3306 126),(R Z6772 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z485,(R (R Z4724 u56 56) u120 120),(R Z7802 u99 99),Z485⟩,⟨Z1336,Z5476,Z1336,Z1336⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6068,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3503,Z6904,Z3503,Z3503⟩⟩,⟨⟨Z703,Z5007,Z703,Z703⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5572 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2612 u118 118),(R Z6316 u80 80),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3737,(R Z7058 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4242 u56 56) u120 120),(R Z7252 u28 28),Z87⟩,⟨(R u84 Z1002 84),Z5298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1888,Z5732,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6652 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7595 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5403,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z5860 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3341,Z6806,Z3341,Z3341⟩⟩,⟨⟨Z538,Z4945,Z538,Z538⟩,⟨Z1373,(R (R Z5500 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u111 Z2428 111),Z6126,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3569,(R Z6937 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z762,Z5030,Z762,Z762⟩,⟨Z1650,(R (R Z5597 u100 100) u127 127),Z1650,Z1650⟩,⟨Z2657,Z6384,Z2657,Z2657⟩,⟨Z3799,(R Z7088 u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4294,(R Z7301 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1018 84),Z5320,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 Z1927 54),(R Z5767 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3047 121),Z6732,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4595,(R Z7692 u28 28),(R Z386 u80 80)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5423 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5972 u80 80),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3390,(R (R Z6841 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z4962 u117 117),Z609,Z609⟩,⟨(R u84 Z1429 84),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),Z6184,(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3615,Z6987,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R (R Z5629 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),Z6452,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3862,(R Z7128 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35870 ok35870)
