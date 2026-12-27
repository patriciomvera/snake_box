import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 8412679162496524402732) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 792708308187611144) (lf 106115691323553) (lf 106115691323553)) (lf 1876195)) (node (node (lf 10268844169) (lf 1144008871808172043) (lf 10268844169) (lf 10268844169)) (node (lf 11745452195) (lf 112162400469046) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 909828289194442764) (lf 1646665) (lf 1646665)) (lf 17181573296)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 139650862661696) (lf 3691405331) (lf 3691405331)) (node (lf 5436465223) (lf 891795196571336726) (lf 5436465223) (lf 5436465223)) (lf 1153061708849987774)) (node (node (lf 101715631349909) (lf 981886979388424220) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 1103489669972656136) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 891802893152731172) (lf 122609976631495) (lf 122609976631495)) (lf 3195179))) (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 102266661453876) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 7453376393276635529224) (lf 13624729795) (lf 13624729795)) (lf 134155788370116)) (node (node (lf 112159850864772) (lf 918834384642424843) (lf 112159850864772) (lf 112159850864772)) (node (lf 846773498580123812) (lf 9371972910223507357750) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259970569) (lf 693635713455046676) (lf 57729259970569) (lf 57729259970569)) (lf 1108019663920054450)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996995733) (lf 136352864600136) (lf 103915996995733) (lf 103915996995733)) (node (lf 1712209) (lf 6494019610548032061466) (lf 1712209) (lf 1712209)) (lf 3547567)) (node (node (lf 120409073868947) (lf 1117004865827602460) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 16443179112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120885321) (lf 104465953521726) (lf 8120885321) (lf 8120885321)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 9371864822732938641460) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 6272559594774731063308) (lf 117111478853765) (lf 117111478853765)) (lf 135255434215590)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150503897146556252218) (lf 11879702695) (lf 11879702695)) (node (lf 12175256455500754599946) (lf 6125012669280108625942) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130791)) (node (node (lf 47832447000599) (lf 9150485864056349065240) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 9150611993433217990732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151123) (lf 936833392271032346) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 7305577260705321746440) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 909831585313407038) (lf 121510733373595) (lf 121510733373595)) (lf 3506497))) (node (node (node (lf 319495) (lf 229387) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 7822257256844736544822) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821732469624815622) (lf 828747003226963980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15168258218)) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 8486403099391829803072) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 7010510428015306260502) (lf 114912724082885) (lf 114912724082885)) (lf 140754200461496)) (node (node (lf 18143619768341) (lf 918828887084204060) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 9371972927815693402198) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 101165808025632) (lf 121510330671253) (lf 121510330671253)) (lf 3391773)) (node (node (lf 10805772432) (lf 8412580083304722071596) (lf 10805772432) (lf 10805772432)) (node (lf 140200551833775) (lf 7453178234893030866952) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418591) (lf 999907976310145094) (lf 69825364418591) (lf 69825364418591)) (lf 3391829)))) (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 139649520484396) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695649) (lf 936849886690279432) (lf 141300197695649) (lf 141300197695649)) (lf 15504007363)) (node (node (lf 106507) (lf 918833285130780683) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8412670160794827784246) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 855760901994168332) (lf 40136939708425) (lf 40136939708425)) (lf 811059)) (node (node (lf 10403111059) (lf 16643981323) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9372062987713613070400) (lf 12148170899) (lf 12148170899)) (node (lf 6375989323) (lf 6272613645666841002010) (lf 6375989323) (lf 6375989323)) (lf 2105599)) (node (node (lf 720660063086346376) (lf 1144016568389681180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136902151184537) (lf 1103463281961631756) (lf 136902151184537) (lf 136902151184537)) (node (lf 122609976533143) (lf 855775195645329446) (lf 122609976533143) (lf 122609976533143)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 8043645206227906461748) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 891787500392595464) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 139275) (lf 1026920777309929483) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 7527136375461634375738) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7047028745) (lf 7674566191972782178324) (lf 7047028745) (lf 7047028745)) (lf 2007221)) (node (node (lf 99516071190661) (lf 8412535036313332006936) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 9371981927318366765128) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448525) (lf 7305703371390492999706) (lf 14027448525) (lf 14027448525)) (lf 3227913)) (node (node (lf 119859250946194) (lf 14362001436) (lf 119859250946194) (lf 119859250946194)) (node (lf 855786745484361882) (lf 1103496271203270726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5704851481) (lf 936856486981271620) (lf 5704851481) (lf 5704851481)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 864774695634010123) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 117659824472116) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 7231790286609372577804) (lf 125907840311429) (lf 125907840311429)) (lf 1108012517094375590)) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 117660227125306) (lf 12819226791) (lf 12819226791)) (node (lf 14698520779) (lf 7453178242589612261398) (lf 14698520779) (lf 14698520779)) (lf 17114783959)) (node (node (lf 84023517546408279848181766) (lf 9150503878454858579992) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 8191093047033168429088) (lf 14295916739) (lf 14295916739)) (lf 3227925)) (node (node (lf 4228112407) (lf 7822239236948668891180) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 6051207670890045292552) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253867210) (lf 7453376426261984362564) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211591))) (node (node (node (lf 1368199) (lf 810742494416699403) (lf 1368199) (lf 1368199)) (node (lf 101166211170440) (lf 8486340043499488362550) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007083520195) (lf 7674539165976971395084) (lf 127007083520195) (lf 127007083520195)) (lf 69826438291535)) (node (node (lf 10805715081) (lf 1144030862041055243) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 8191147084731138834454) (lf 112713566560397) (lf 112713566560397)) (lf 2007261)) (node (node (lf 2214797335) (lf 864790088797028380) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 7305793446681575456800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553)) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 1144019871287656622) (lf 6051252706886319079432) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610245099727) (lf 122053173510238) (lf 122610245099727) (lf 122610245099727)) (lf 3293529)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 9150620983040286703660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602263833815416992) (lf 7674701293364533772296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1876069)) (node (node (lf 1155085) (lf 981883680853491723) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 8486466144289054965814) (lf 3020201997) (lf 3020201997)) (node (lf 7047028807) (lf 891789699415851020) (lf 7047028807) (lf 7047028807)) (lf 2007267)) (node (node (lf 14161240211) (lf 837753097467166744) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9371864833728054919240) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 7453205266386399789082) (lf 7449862223) (lf 7449862223)) (lf 2105537)) (node (node (lf 828750302635262088) (lf 1026926274868150300) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576050203) (lf 1103496267310956556) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917328870719638) (lf 999890383721447462) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326257))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9371810779537410097204) (lf 1368103) (lf 1368103)) (node (lf 117111478853827) (lf 936823496263729160) (lf 117111478853827) (lf 117111478853827)) (lf 57731273252903)) (node (node (lf 647185) (lf 954865381221548043) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8412580091001303466042) (lf 4228259887) (lf 4228259887)) (node (lf 114912455598217) (lf 101165002719252) (lf 114912455598217) (lf 114912455598217)) (lf 8121147479)) (node (node (lf 810731505810817156) (lf 102264782405656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9150548943038434689100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 8191210137324945391642) (lf 14027432081) (lf 14027432081)) (lf 3178765)) (node (node (lf 18143888187405) (lf 15435874332) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559221) (lf 5460866824533992112136) (lf 12953559221) (lf 12953559221)) (node (lf 1794139) (lf 108864000032838) (lf 1794139) (lf 1794139)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 94560953008139) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 126455917625396) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 8191020978444014092300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500738633)) (node (node (lf 2214731789) (lf 13691314252) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981897982156300482) (lf 828750302432985110) (lf 981897982156300482) (lf 981897982156300482)) (lf 16577650871)) (node (node (lf 118209782161559) (lf 9371909843336049639448) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 136353669906516) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 828759099197227040) (lf 14430134419) (lf 14430134419)) (lf 3277079)) (node (node (lf 35736342749213) (lf 9371765739143089799212) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405487) (lf 8191029983444245594120) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 7674755369545411149892) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 918828887084204043) (lf 40133852274697) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 7896071254737473241142) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486173379) (lf 7305631306099873546252) (lf 127007486173379) (lf 127007486173379)) (lf 1648386740299874350)) (node (node (lf 14027071633) (lf 1117010364392734806) (lf 14027071633) (lf 14027071633)) (node (lf 1450129) (lf 9150539929242110165056) (lf 1450129) (lf 1450129)) (node (lf 121509793800333) (lf 999900282413105174) (lf 121509793800333) (lf 121509793800333)) (lf 2089087)) (node (node (lf 1677893641) (lf 864791188308672540) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 136354743648356) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839151127) (lf 891800694129475616) (lf 5839151127) (lf 5839151127)) (lf 3227941)) (node (node (lf 11208532131) (lf 9371846803936382615596) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 7231844327605877866504) (lf 175926223028272) (lf 175926223028272)) (lf 122610177982670) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8412535051706494795828) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 7453367386077380771848) (lf 13356277955) (lf 13356277955)) (lf 57731139018789)) (node (node (lf 95117487743109) (lf 1026919677798285323) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 126456051843126) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 828747003763834900) (lf 57729796874309) (lf 57729796874309)) (lf 2023603)) (node (node (lf 29139004497941) (lf 7527046284777389129752) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (node (lf 13893198023) (lf 6272640667264605274138) (lf 13893198023) (lf 13893198023)) (lf 3252619)) (node (node (lf 50031738707987) (lf 1117002666804314140) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 134701315375142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 891809490222497840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7896125296833490157620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 5682263784414951669772) (lf 125908377182403) (lf 125908377182403)) (lf 108203214755541699262988326)) (node (node (lf 385055) (lf 12482723851) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 114362699792520) (lf 7674755343157132083220) (lf 114362699792520) (lf 114362699792520)) (lf 8523800631)) (node (node (lf 954862087049461892) (lf 8412580072309605793816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 882790196339834906) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 1279039888305586188) (lf 1144039658134208540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 5534689829625983565832) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 7674728344649111994430) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 112155286536203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 9150611980239078457396) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 6493929530858903093260) (lf 1630279) (lf 1630279)) (lf 1851594)) (node (node (lf 5435957257) (lf 963886877550231636) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 9371972912422530613306) (lf 11879702701) (lf 11879702701)) (node (lf 42336231399437) (lf 720658410730946582) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161192)) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 125358687682646) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 891813892027105312) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 9371783753541599313964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200686117039) (lf 6272586614173472079880) (lf 140200686117039) (lf 140200686117039)) (node (lf 121510666338508) (lf 999906876395864132) (lf 121510666338508) (lf 121510666338508)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 11543830572) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 9150449851752004452406) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 765688909446594572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2097360)) (node (node (lf 1543675923) (lf 1144034160575987723) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 990904631520952460) (lf 855766399954960406) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884563509310)) (node (node (lf 88520954929289) (lf 864793387331960860) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 139654620758136) (lf 12416639129) (lf 12416639129)) (node (lf 5839052823) (lf 7453250307880231714852) (lf 5839052823) (lf 5839052823)) (lf 3260711)) (node (node (lf 11476983971) (lf 9371864818334892130348) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 738665112659066888) (lf 106115691421873) (lf 106115691421873)) (lf 1144036915530088654) (lf 3277151))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 119858310889516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744817) (lf 855785093397463048) (lf 141300197744817) (lf 141300197744817)) (lf 15369789635)) (node (node (lf 13490069641) (lf 819754091852234763) (lf 13490069641) (lf 13490069641)) (node (lf 12550791339) (lf 8412634131997808754742) (lf 12550791339) (lf 12550791339)) (node (lf 44535120453701) (lf 936849886958714892) (lf 44535120453701) (lf 44535120453701)) (lf 974947)) (node (node (lf 10403094675) (lf 15435874315) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 9150611986836148224064) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 999881587628425238) (lf 6376005711) (lf 6376005711)) (lf 140754602934462)) (node (node (lf 101715094446217) (lf 12482723868) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614280857) (lf 1103490769484300296) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976631447) (lf 855785095410728998) (lf 122609976631447) (lf 122609976631447)) (lf 3244331))) (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 8412553066105004310580) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 7674737322161552801800) (lf 14161600707) (lf 14161600707)) (lf 134155788370084)) (node (node (lf 918828891648401540) (lf 954863182198259723) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 9371981917422762115126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7047094345) (lf 828750302298767380) (lf 7047094345) (lf 7047094345)) (lf 2040053)) (node (node (lf 99516071190675) (lf 6863008534118911098904) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 139651399532616) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396576851988690042896) (lf 828755800259641370) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3383707)) (node (node (lf 12483518610) (lf 14227767324) (lf 12483518610) (lf 12483518610)) (node (lf 855787295844221082) (lf 1103490773510832196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5839069209) (lf 104465953570878) (lf 5839069209) (lf 5839069209)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 116560312827956) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 6493920523659648335884) (lf 125907571875973) (lf 125907571875973)) (lf 127008761233574)) (node (node (lf 1695889) (lf 12885426187) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (node (lf 120410416455883) (lf 6272586621870053474326) (lf 120410416455883) (lf 120410416455883)) (lf 16712130775)) (node (node (lf 84022336846697872777953286) (lf 7896125281440327368728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 9371972922318135263308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586627) (lf 999883787054333978) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 7674512142180183867400) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 8191291221909447508030) (lf 122610245066955) (lf 122610245066955)) (lf 3522881))) (node (node (node (lf 581639) (lf 125351036682247) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 7896044233139708969014) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768226848774) (lf 7010456379322219577356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 827469)) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301387) (lf 7305658333195195957270) (lf 121510062301387) (lf 121510062301387)) (lf 2105589)) (node (node (lf 13745439023113) (lf 963864884028997660) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 9371981935014948159574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 7305766425083811184672) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925)) (node (node (lf 12886220952) (lf 8486367059599694495788) (lf 12886220952) (lf 12886220952)) (node (lf 864796144299327662) (lf 7674539163777948139528) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12913148743045081579550) (lf 108859033976902) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490133)))) (node (node (node (node (lf 286727) (lf 3539303) (lf 286727) (lf 286727)) (node (lf 29140078338053) (lf 8486529189186280128556) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197630113) (lf 101164197412872) (lf 141300197630113) (lf 141300197630113)) (lf 15504007331)) (node (node (lf 221195) (lf 954862082686615563) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9371900852629469298742) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 7305793435686459179020) (lf 5436416071) (lf 5436416071)) (lf 679987)) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 112163608428616) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 828750302701420570) (lf 7449731147) (lf 7449731147)) (lf 17249067201)) (node (node (lf 828750302635278484) (lf 918839882200645660) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 134702523580428) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 7305793449980110340134) (lf 135804653068439) (lf 135804653068439)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 105565196386356) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 7674755336560062316552) (lf 1613893) (lf 1613893)) (lf 61029942616163)) (node (node (lf 139271) (lf 900822184887795723) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 7822284280641524072506) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 720657311219318804) (lf 114912455614661) (lf 114912455614661)) (lf 2023543)) (node (node (lf 117108257235077) (lf 9371765728147973521432) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 116561923440716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 7453277323980437848090) (lf 14027448521) (lf 14027448521)) (lf 3260681)) (node (node (lf 18143888236565) (lf 1026938369496236060) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 134703462809670) (lf 12953559227) (lf 12953559227)) (node (lf 8120868889) (lf 107764488405060) (lf 8120868889) (lf 8120868889)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 963853892201398296) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 8412679166894570913844) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755045)) (node (node (lf 113261375783046) (lf 1144024264971190283) (lf 113261375783046) (lf 113261375783046)) (node (lf 1450033) (lf 9371909862027747311674) (lf 1450033) (lf 1450033)) (node (lf 13893198019) (lf 693636813369327638) (lf 13893198019) (lf 13893198019)) (lf 17114783927)) (node (node (lf 84023517546408279781031942) (lf 116558433779736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 9371927890719907987540) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 738678306798600224) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 6375596055) (lf 7896026213243641315372) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 828744803935240200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 7674737355146901635140) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227975))) (node (node (node (lf 1630343) (lf 819749693805658123) (lf 1630343) (lf 1630343)) (node (lf 101166882275464) (lf 9150422830154240180278) (lf 101166882275464) (lf 101166882275464)) (node (lf 118211393167559) (lf 693631315811188748) (lf 118211393167559) (lf 118211393167559)) (lf 69826438291503)) (node (node (lf 11879456905) (lf 981902375571374166) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8412634137495366893632) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301381) (lf 792716004769005590) (lf 121510062301381) (lf 121510062301381)) (lf 2007229)) (node (node (lf 1677910025) (lf 918833285130780700) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 139652607492186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 882793494874718240) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244321)) (node (node (lf 2617548835) (lf 8412616112101741101100) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298414) (lf 6493974564656153624584) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 140202699612375) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 6863008549512073887796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294659) (lf 855758702970912776) (lf 4765294659) (lf 4765294659)) (lf 7047258211)) (node (node (lf 42334217805837) (lf 12080021511) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 9371909859828724056118) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 4899528713) (lf 5903633724897170210836) (lf 4899528713) (lf 4899528713)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 10200776728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 7674566195271317061658) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 1269787) (lf 1116998268757737500) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 134699570495500) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553951382) (lf 999890384124100646) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375413))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 109963242962996) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907571876035) (lf 999873891047030792) (lf 125907571876035) (lf 125907571876035)) (lf 61029808365607)) (node (node (lf 253963) (lf 963872580610506763) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 8486367067296275890234) (lf 7449485359) (lf 7449485359)) (node (lf 114362699792580) (lf 855765300040679444) (lf 114362699792580) (lf 114362699792580)) (lf 8121147447)) (node (node (lf 954846693886673028) (lf 9371783742546483036184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424645268) (lf 9371909871923351961676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 855768598575562778) (lf 14027399313) (lf 14027399313)) (lf 3195149)) (node (node (lf 10477894764999764770828) (lf 16643981340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 5682227753418909384712) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 936859785516154954) (lf 52232909840411) (lf 52232909840411)) (lf 3277119))) (node (node (node (lf 11074183301) (lf 98959536390155) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 136351522422836) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 666609717644263436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621353597059760200)) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 136351925076026) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1679437) (lf 7010483406417541988374) (lf 1679437) (lf 1679437)) (lf 9372063017957162926262)) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 139652204838996) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 792721502327144480) (lf 14698569923) (lf 14698569923)) (lf 3293463)) (node (node (lf 35736342732825) (lf 7084387488397454164012) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117051) (lf 675614717875765256) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853205) (lf 909834883848290372) (lf 14832853205) (lf 14832853205)) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 954857684640038923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 105565330604086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127008023044291) (lf 7674566187574735667212) (lf 127008023044291) (lf 127008023044291)) (lf 13503584176538181550126)) (node (node (lf 14027202705) (lf 1144031961552699403) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 9371900858127027437632) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989769924) (lf 101165136936982) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826438225983)) (node (node (lf 2214797321) (lf 918834384642424860) (lf 2214797321) (lf 2214797321)) (node (lf 12953526455) (lf 139653278580836) (lf 12953526455) (lf 12953526455)) (node (lf 6376054855) (lf 909815092638990368) (lf 6376054855) (lf 6376054855)) (lf 3162407)) (node (node (lf 11476967587) (lf 7822338316140471222316) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028256) (lf 7305631303900850290696) (lf 175926223028256) (lf 175926223028256)) (lf 139652943790294) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 9371765743541136310324) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 7674728314962298044424) (lf 13624713411) (lf 13624713411)) (lf 6778560549)) (node (node (lf 112711552868493) (lf 1144013269854748683) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 136351656640566) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 7010456383720266088468) (lf 44535120437257) (lf 44535120437257)) (lf 1859795)) (node (node (lf 46731190542357) (lf 7895981166252251250712) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856932) (lf 119860189937736) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966972619) (lf 7231871359099246788634) (lf 14966972619) (lf 14966972619)) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 1144024264971190300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 134703329247300) (lf 103916399583387) (lf 103916399583387)) (node (lf 5839167561) (lf 891817192172601406) (lf 5839167561) (lf 5839167561)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 112162266251316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 5903624713299868942348) (lf 117111747322053) (lf 117111747322053)) (lf 127008828350631)) (node (node (lf 647199) (lf 1026922976333217803) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 9371846811632964010042) (lf 7449468967) (lf 7449468967)) (node (lf 114362699776136) (lf 909808495569223700) (lf 114362699776136) (lf 114362699776136)) (lf 7986798647)) (node (node (lf 954862087250813060) (lf 9371810764144247308312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 126457528238156) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 8191246166121964421146) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 2214846491) (lf 7379508371979579588652) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 5682263782215928414216) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 882809987549134910) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425))) (node (node (node (lf 1105927) (lf 116557292929052) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 9150620987438333214772) (lf 12416589989) (lf 12416589989)) (node (lf 56630687899719) (lf 7305586270103599759372) (lf 56630687899719) (lf 56630687899719)) (lf 1851562)) (node (node (lf 3288604689) (lf 981901276059746388) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 9371981919621785370682) (lf 11879702701) (lf 11879702701)) (node (lf 5167996941) (lf 7305649325995941199894) (lf 5167996941) (lf 5167996941)) (lf 140754200477940)) (node (node (lf 963870386017198214) (lf 139648178307096) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933397) (lf 909828290536620064) (lf 5704933397) (lf 5704933397)) (lf 3244315)) (node (node (lf 10625612834976808763408) (lf 7379562415175108132908) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105015911309487) (lf 828747002958528520) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 909835983359918150) (lf 1826911) (lf 1826911)) (lf 3293521))) (node (node (node (lf 9740205143287027277830) (lf 11543085067) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102815948431523) (lf 109963377180726) (lf 102815948431523) (lf 102815948431523)) (node (lf 8486466154191170060422) (lf 7305703363693911605260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2097328)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 990906280989720716) (lf 7305793441184017317910) (lf 990906280989720716) (lf 990906280989720716)) (lf 141304358756543)) (node (node (lf 101715631349911) (lf 918836583665713180) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 9372063007504822370404) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 7305793448880598712356) (lf 52232641470487) (lf 52232641470487)) (lf 3309863)) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 7305658325498614562824) (lf 106115691389105) (lf 106115691389105)) (lf 1859683) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 882806691161735176) (lf 106115557105825) (lf 106115557105825)) (lf 15369789603)) (node (node (lf 13490135177) (lf 837768490630152203) (lf 13490135177) (lf 13490135177)) (node (lf 12550758563) (lf 9371864823832450269238) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 999900281742016524) (lf 4899528773) (lf 4899528773)) (lf 974931)) (node (node (lf 12013707411) (lf 16643981319) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 9371972915721065496640) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 6051252716781923729434) (lf 7449747535) (lf 7449747535)) (lf 140204243140798)) (node (node (lf 101715631349897) (lf 1026922976333217820) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 1103496267042521096) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 999900283486847014) (lf 118211661586583) (lf 118211661586583)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 9371783757939645825076) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 8191246156226359771144) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436)) (node (node (lf 112161729937549) (lf 12214919222) (lf 112161729937549) (lf 112161729937549)) (node (lf 846773498580123788) (lf 9372062982216054931510) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436416009) (lf 7010483405318030360596) (lf 5436416009) (lf 5436416009)) (lf 2007269)) (node (node (lf 117108257235091) (lf 7084369463003828371480) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 9150611991234194735176) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513254010252492816) (lf 7453250302382673575962) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3178761)) (node (node (lf 14631002258) (lf 1026937269984591900) (lf 14631002258) (lf 14631002258)) (node (lf 855787295844155546) (lf 1103496271069052996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120885273) (lf 891820490707484740) (lf 8120885273) (lf 8120885273)) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8412670159695316156468) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 828743704692031500) (lf 125908377247941) (lf 125908377247941)) (lf 1108012517094375590)) (node (node (lf 1433735) (lf 1026926274868150279) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 9150539925943575281722) (lf 11745452199) (lf 11745452199)) (node (lf 13893214411) (lf 7010456384819777716246) (lf 13893214411) (lf 13893214411)) (lf 16712130743)) (node (node (lf 84023517438318590189256710) (lf 112160387203096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503480342) (lf 9372062994310682837068) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430150867) (lf 828752502127362080) (lf 14430150867) (lf 14430150867)) (lf 3178773)) (node (node (lf 4228112411) (lf 7084369473998944649260) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 666607518621007880) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 936853183077679166) (lf 122610245066907) (lf 122610245066907)) (lf 3547567))) (node (node (node (lf 1122439) (lf 125353386082332) (lf 1122439) (lf 1122439)) (node (lf 101166882275492) (lf 102266795671606) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768159698950) (lf 7305604284502109274124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 827437)) (node (node (lf 11879456909) (lf 1026937269984591883) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 9371846814931498893376) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 8191102048734865047574) (lf 114912724082829) (lf 114912724082829)) (lf 2105565)) (node (node (lf 1677910037) (lf 11543085084) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 125358956118106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 8191210140623480274976) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490077)) (node (node (lf 12886220944) (lf 9371810775139363586092) (lf 12886220944) (lf 12886220944)) (node (lf 1144019871287689398) (lf 693629116385280008) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 12913288357382309134366) (lf 936859780147445834) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 7231979435594699227144) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859779)) (node (node (lf 352267) (lf 963869285364187188) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 7453376395475658784780) (lf 57729796874311) (lf 57729796874311)) (lf 1666396739890462770)) (node (node (lf 14161207443) (lf 17046683659) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8412634141893413404744) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 7010483408616565243930) (lf 6375989319) (lf 6375989319)) (lf 2105593)) (node (node (lf 828746454143238280) (lf 954868679756480540) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9150449853405433594008) (lf 1103489670241091596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135804116066455) (lf 8191246172719034187814) (lf 135804116066455) (lf 135804116066455)) (lf 3260721))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 8412580087702768582708) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 909801898499457032) (lf 55531042054213) (lf 55531042054213)) (lf 61029942616135)) (node (node (lf 253969) (lf 918836583665713163) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 7896071256936496496698) (lf 3288719403) (lf 3288719403)) (node (lf 110514274869385) (lf 7453250299084138692628) (lf 110514274869385) (lf 110514274869385)) (lf 8523817079)) (node (node (lf 117110136316053) (lf 7084387477402337886232) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 8412670172889455689804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 855785094605422618) (lf 14027432137) (lf 14027432137)) (lf 3293449)) (node (node (lf 18143888236557) (lf 14630469660) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 134703462858822) (lf 12685107381) (lf 12685107381)) (node (lf 8120770585) (lf 936857586492899398) (lf 8120770585) (lf 8120770585)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 119858847760436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7453151215494289850380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 57731273498697)) (node (node (lf 1187857) (lf 954875276826345483) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 119859250413626) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698537163) (lf 6051252714582900473878) (lf 14698537163) (lf 14698537163)) (lf 16577781975)) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 7010510433512864399392) (lf 14698602707) (lf 14698602707)) (lf 3211543)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 7010438362724686807048) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999920078253801626) (lf 891820485338775620) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260743))) (node (node (node (lf 1122313) (lf 837764092583575563) (lf 1122313) (lf 1122313)) (node (lf 101166882259080) (lf 7379562420672666271798) (lf 101166882259080) (lf 101166882259080)) (node (lf 127008023060679) (lf 828750301761896460) (lf 127008023060679) (lf 127008023060679)) (lf 1648386740300070958)) (node (node (lf 14026940553) (lf 14362402902) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 9150503900445091135552) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 855785094336987158) (lf 114912724033677) (lf 114912724033677)) (lf 1810621)) (node (node (lf 18143619751945) (lf 12080021532) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 9150612001129799385178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 7674737335355692335136) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 2885984291) (lf 8486403088396713525292) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (lf 140202699612367) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 7084369478396991160372) (lf 11611185315) (lf 11611185315)) (node (lf 5033730115) (lf 855758703373565960) (lf 5033730115) (lf 5033730115)) (lf 6778806309)) (node (node (lf 81000833945388945089052676) (lf 12080701492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 119858981978166) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 828744804740546580) (lf 57729259986953) (lf 57729259986953)) (lf 2023651)) (node (node (lf 1220629) (lf 6715389545532692463640) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8412670170690432434248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448519) (lf 720660609754202138) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 50031738724379) (lf 1144019866924613660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1103490770423824406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108003719927611542) (lf 855780693606121520) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 9150485879449511854132) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 74774173515784) (lf 117111747289283) (lf 117111747289283)) (lf 56631493189671)) (node (node (lf 385035) (lf 981886979388424203) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 9150449853951027707962) (lf 3154468903) (lf 3154468903)) (node (lf 936859236700815496) (lf 7674737328758622568468) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800679)) (node (node (lf 954862087250813074) (lf 7822284261949826400280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 7305793443383040573466) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244301)) (node (node (lf 1279039888305635348) (lf 17046683676) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 5903588682303826657288) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275530) (lf 122058139566174) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309887))) (node (node (node (lf 13221666949) (lf 100059182235659) (lf 13221666949) (lf 13221666949)) (node (lf 12416589991) (lf 139650057355316) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 666609718046916620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621361843598311496)) (node (node (lf 2214731785) (lf 1026932871938015243) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 139650460008506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921925) (lf 7305631311597431685142) (lf 44535388921925) (lf 44535388921925)) (lf 2039929)) (node (node (lf 819738705199775878) (lf 125354526933016) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 9371972926716181774420) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569875) (lf 855785095008075808) (lf 14698569875) (lf 14698569875)) (lf 3326231)) (node (node (lf 35736342732817) (lf 102266124582956) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372719) (lf 5903651732698609958920) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853197) (lf 8191291225207982391364) (lf 14832853197) (lf 14832853197)) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 963864884028997643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 8412580088802280210486) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127008023109831) (lf 6272631652368769122316) (lf 127008023109831) (lf 127008023109831)) (lf 13503584176538181550126)) (node (node (lf 7674638256168252833928) (lf 14630469639) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 7305766419586253045782) (lf 936861435992506508) (lf 936861435992506508)) (lf 1720444884563640414)) (node (node (lf 84122774184073) (lf 12214255644) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 136354877866086) (lf 106115288719513) (lf 106115288719513)) (node (lf 7986733143) (lf 936836690403262496) (lf 7986733143) (lf 7986733143)) (lf 3211559)) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 7674566185375712411656) (lf 175926222913568) (lf 175926222913568)) (lf 139652943790286) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 7084387492795500675124) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (lf 13134550210374361710628)) (node (node (lf 112711552835717) (lf 837769590141796363) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 139650191573046) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028805) (lf 7305604288900155785236) (lf 7047028805) (lf 7047028805)) (lf 1859763)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 125357748158536) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966972615) (lf 7674593216869081333786) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 13690830876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 134703463465030) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120885333) (lf 909831590682116158) (lf 8120885333) (lf 8120885333)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8412634130898297126964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 6051198665889813790732) (lf 125907840344261) (lf 125907840344261)) (lf 135805189808295)) (node (node (lf 81605370723245044590002182) (lf 1144016568389681163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 112162668904506) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 999880488116797460) (lf 1663051) (lf 1663051)) (lf 7986667575)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 136353133035596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107619411) (lf 891797395997245466) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 2214846487) (lf 7527082324569524437036) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956091) (lf 5903624711100845686792) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 7674737351848366751806) (lf 122610379350219) (lf 122610379350219)) (lf 3408193))) (node (node (node (lf 73735) (lf 117656804573212) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 9371981916323250487348) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 6125012663782550487052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1654954)) (node (node (lf 5436088337) (lf 981901273039798283) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 9372062984415078187066) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 738672809240461334) (lf 44535388872717) (lf 44535388872717)) (lf 1153058410315284664)) (node (node (lf 963870385950048390) (lf 9150611964845915668504) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 136353804124246) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704818709) (lf 936849888300892192) (lf 5704818709) (lf 5704818709)) (lf 3277083)) (node (node (lf 106113677861009) (lf 7527136367765052981292) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551866551) (lf 7231817306008113594376) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 936857581124190278) (lf 69825364451415) (lf 69825364451415)) (lf 3342673))) (node (node (node (lf 10268778629) (lf 1026915279751708679) (lf 10268778629) (lf 10268778629)) (node (lf 11611234467) (lf 9371846809433940754486) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 855785093665898508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1704112)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 7674737329858134196246) (lf 1695823) (lf 1695823)) (lf 140754603131102)) (node (node (lf 101715094462601) (lf 954865381221548060) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 1103458883646619656) (lf 12953526453) (lf 12953526453)) (node (lf 52232641372183) (lf 7453376408669798318116) (lf 52232641372183) (lf 52232641372183)) (lf 3326247)) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 747672311913824264) (lf 106115691389089) (lf 106115691389089)) (lf 6913040483) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 136350985551916) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115288670369) (lf 891813890416492552) (lf 106115288670369) (lf 106115288670369)) (lf 1892579)) (node (node (lf 7379382255801213173892) (lf 864790088797028363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57729259987013) (lf 101164465848332) (lf 57729259987013) (lf 57729259987013)) (lf 974899)) (node (node (lf 14161191059) (lf 16644104312) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 9371981922920320254016) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 6125039693076896153626) (lf 5302214727) (lf 5302214727)) (lf 17249067257)) (node (node (lf 6789122479188201341064) (lf 1116994970222805020) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 134699302060040) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 7305766428382346068006) (lf 135804653068487) (lf 135804653068487)) (lf 3178801))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 7527136372163099492404) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 891787499989942280) (lf 14161633475) (lf 14161633475)) (lf 134155788124324)) (node (node (lf 112161729912964) (lf 12214255627) (lf 112161729912964) (lf 112161729912964)) (node (lf 846771849111306380) (lf 7379562422871689527354) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874249) (lf 7305631310497920057364) (lf 57729796874249) (lf 57729796874249)) (lf 2007253)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 9371972920119112007752) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858317001) (lf 828759098794573850) (lf 114912858317001) (lf 114912858317001)) (lf 3211529)) (node (node (lf 14631256219) (lf 1144030862041055260) (lf 14631256219) (lf 14631256219)) (node (lf 846779546229620890) (lf 134703328591940) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120868937) (lf 909834889216999492) (lf 8120868937) (lf 8120868937)) (lf 3522871))) (node (node (node (lf 10000343173) (lf 83571943637016) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 9371900851529957670964) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 7010429357724455305228) (lf 117111747289221) (lf 117111747289221)) (lf 135255433986214)) (node (node (lf 1695879) (lf 954873077803057163) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 9371900854828492554298) (lf 12819226795) (lf 12819226795)) (node (lf 13758980291) (lf 7305604289999667413014) (lf 13758980291) (lf 13758980291)) (lf 17114783975)) (node (node (lf 84023517546404981246148614) (lf 8412634115505134338072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 117661971955796) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 7453223284083444187168) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 6375596059) (lf 7379517379178834346028) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 5903633718300100444168) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 999903577860980798) (lf 122610245001371) (lf 122610245001371)) (lf 3162439))) (node (node (node (lf 1237127) (lf 125351036682251) (lf 1237127) (lf 1237127)) (node (lf 96768164659336) (lf 8412553067204515938358) (lf 96768164659336) (lf 96768164659336)) (node (lf 118210990497987) (lf 7453178237092054122508) (lf 118210990497987) (lf 118210990497987)) (lf 630829)) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 1450157) (lf 7822338327135587500096) (lf 1450157) (lf 1450157)) (node (lf 121509793849541) (lf 7305703369191469744150) (lf 121509793849541) (lf 121509793849541)) (lf 2105533)) (node (node (lf 18143619768329) (lf 1026915279751708700) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 126458467762266) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 855771897513099296) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522845)) (node (node (lf 105563922038928) (lf 7527172396562072010796) (lf 105563922038928) (lf 105563922038928)) (node (lf 1144019871287689390) (lf 693629116787933192) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105785658223678075989245982) (lf 999913473465630800) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 9371972904725949218860) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933595480224) (lf 7305766411889671651336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859747)) (node (node (lf 614411) (lf 963869282075574283) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 8412679167994082541622) (lf 3288703013) (lf 3288703013)) (node (lf 44535120453641) (lf 891789699013197836) (lf 44535120453641) (lf 44535120453641)) (lf 2023669)) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 9150503904843137646664) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 7305631313796454940698) (lf 7449731143) (lf 7449731143)) (lf 17249018049)) (node (node (lf 828750302635278472) (lf 12885426204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 1103490769752735756) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 891803992664358950) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309873))) (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 9150449850652492824628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342723) (lf 8191291192222633558024) (lf 112713432342723) (lf 112713432342723)) (lf 61029942616103)) (node (node (lf 385041) (lf 954865384644313146) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614601) (lf 855785094202769428) (lf 114912455614601) (lf 114912455614601)) (lf 8121147495)) (node (node (lf 117110136283269) (lf 7822257240352062128152) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912724066449) (lf 891813891624452122) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 15944730714125) (lf 15301640220) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 134704133898320) (lf 12685107373) (lf 12685107373)) (node (lf 1549285556453179416) (lf 999907981276201030) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 10200743947) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 125356405981236) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 7674512144379207122956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500755017)) (node (node (lf 1140957193) (lf 981896874993221643) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 125356808634426) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698504387) (lf 6493974572352735019030) (lf 14698504387) (lf 14698504387)) (lf 16577781943)) (node (node (lf 118207768879251) (lf 8412679151501408124952) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 747685506053357600) (lf 14430134467) (lf 14430134467)) (lf 3227927)) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 7305586267904576503816) (lf 106115691405495) (lf 106115691405495)) (node (lf 990912328639266970) (lf 891820485741428804) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293511))) (node (node (node (lf 40133852209157) (lf 900814488306286603) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 7822284278442500816950) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 7010483400919983849484) (lf 118211393151171) (lf 118211393151171)) (lf 1648378493358686254)) (node (node (lf 11879587985) (lf 1035945571099918422) (lf 11879587985) (lf 11879587985)) (node (lf 1581233) (lf 116561118134336) (lf 1581233) (lf 1581233)) (node (lf 121510062301325) (lf 891813891356016662) (lf 121510062301325) (lf 121510062301325)) (lf 140753864720572)) (node (node (lf 2214797333) (lf 837769590141796380) (lf 2214797333) (lf 2214797333)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (node (lf 5839151175) (lf 8191246169420499304480) (lf 5839151175) (lf 5839151175)) (lf 3195173)) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 7010483398720960593928) (lf 35738356162593) (lf 35738356162593)) (lf 140202699579599) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 7305793433487435923464) (lf 5033746499) (lf 5033746499)) (lf 7047258149)) (node (node (lf 81000834017446539126980612) (lf 12080021515) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 125356540198966) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 7305586274501646270484) (lf 5436416069) (lf 5436416069)) (lf 2023635)) (node (node (lf 29139004465171) (lf 7084324427007554584600) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9371900862525073948744) (lf 1482805) (lf 1482805)) (node (lf 14966989007) (lf 7305649328194964455450) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 50031738740763) (lf 13422362652) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 1103490771497566246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108007568553853078) (lf 8191246178216592326704) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 9371846808334429126708) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 5534689831825006821388) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231)) (node (node (lf 647179) (lf 12482723847) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (node (lf 110514207752328) (lf 891794097059708948) (lf 110514207752328) (lf 110514207752328)) (lf 8523800663)) (node (node (lf 7822230218758660702340) (lf 105563317338136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 9150566957436944203852) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 7674728324857902694426) (lf 1728595) (lf 1728595)) (lf 3260685)) (node (node (lf 1279038238836817932) (lf 1117018059967332380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864795044787683500) (lf 7305541231908302716936) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558297154224275482) (lf 7305793463174249873470) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326271))) (node (node (node (lf 13221798021) (lf 102258473926667) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 8486529193584326639668) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 5903633720499123699724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15235375275)) (node (node (lf 3288473609) (lf 1144026463994478603) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430800) (lf 9150611983537613340730) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388921869) (lf 8191075027137100775446) (lf 44535388921869) (lf 44535388921869)) (lf 8121147497)) (node (node (lf 963853893275631750) (lf 126454038577176) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 8043744303020015894674) (lf 882806692772347936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162395)) (node (node (lf 87045020344130017658339344) (lf 8412553061706957799468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200686117047) (lf 6125012661583527231496) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832804045) (lf 936856481612562500) (lf 14832804045) (lf 14832804045)) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 981879282806915083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 8486367065097252634678) (lf 102816082665643) (lf 102816082665643)) (node (lf 7896134315035445444742) (lf 7305658327697637818380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17248690353)) (node (node (lf 1204243) (lf 1026940568519524363) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9371909865326282195008) (lf 3691421747) (lf 3691421747)) (node (lf 990906280989769868) (lf 855766399552307222) (lf 990906280989769868) (lf 990906280989769868)) (lf 1720444884563640382)) (node (node (lf 101715094462613) (lf 1144014369366392860) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 139653412798566) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054807) (lf 999887085186564128) (lf 6376054807) (lf 6376054807)) (lf 3227943)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 720650714149552136) (lf 106115691421881) (lf 106115691421881)) (lf 139652943757518) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 7822257255745224917044) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 882780300735184904) (lf 15235326147) (lf 15235326147)) (lf 125909316706469)) (node (node (lf 94567664820356) (lf 864791188308672523) (lf 94567664820356) (lf 94567664820356)) (node (lf 103915460010125) (lf 9150611981338590085174) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899512329) (lf 7674539170375017906196) (lf 4899512329) (lf 4899512329)) (lf 1728691)) (node (node (lf 46732801187861) (lf 8412490000317058220056) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347742228) (lf 126457259802696) (lf 169328347742228) (lf 169328347742228)) (node (lf 999913480378728646) (lf 8191102050933888303130) (lf 999913480378728646) (lf 999913480378728646)) (lf 3449251)) (node (node (lf 85232590957989897410068490) (lf 1026932871938015260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 134704134553680) (lf 102816351084699) (lf 102816351084699)) (node (lf 5839167513) (lf 999903583229689918) (lf 5839167513) (lf 5839167513)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 9150503893848021368884) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 6124985642184786214924) (lf 125908377215173) (lf 125908377215173)) (lf 135255434215622)) (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8412634134196832010298) (lf 11879702699) (lf 11879702699)) (node (lf 12175256455500821782538) (lf 5903651740395191353366) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 17114800375)) (node (node (lf 30238650343447) (lf 8486403077401597247512) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 139651667968076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151171) (lf 936833391868379162) (lf 5839151171) (lf 5839151171)) (lf 3260687)) (node (node (lf 4228128799) (lf 98967589650476) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 828743704423596040) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350171) (lf 891817186803892286) (lf 122610379350171) (lf 122610379350171)) (lf 3440961))) (node (node (node (lf 188423) (lf 119852807454731) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 7379535399074901999670) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 6272586616372495335436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15168258218)) (node (node (lf 5436219409) (lf 14227767303) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 109964048269376) (lf 1450159) (lf 1450159)) (node (lf 5167947789) (lf 828753600967917590) (lf 5167947789) (lf 5167947789)) (lf 1153058410315284664)) (node (node (lf 1253401) (lf 819749693805658140) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 139652339056726) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531270608053633044) (lf 999900283084193824) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375389)) (node (node (lf 105563922038928) (lf 105564659515436) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200551866543) (lf 7305604282303086018568) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451359) (lf 999907975907491910) (lf 69825364451359) (lf 69825364451359)) (lf 3375445))) (node (node (node (lf 13490004101) (lf 1026915279751708683) (lf 13490004101) (lf 13490004101)) (node (lf 12550774955) (lf 7822338321638029361206) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 882806691430170636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17181573296)) (node (node (lf 5570224147) (lf 15301640203) (lf 5570224147) (lf 5570224147)) (node (lf 3691405347) (lf 136352327729216) (lf 3691405347) (lf 3691405347)) (node (lf 5436465227) (lf 8191246163922941165590) (lf 5436465227) (lf 5436465227)) (lf 140754603131070)) (node (node (lf 88520954912905) (lf 963872580610506780) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 134702523547656) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 8191246171619522560036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162411)) (node (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744825) (lf 747672312316477448) (lf 141300197744825) (lf 141300197744825)) (lf 15504023779) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p30640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dde37286ed08190f3615c81c507223a941e6877710521ec23eac7b90fa93d8629684f28eaf20dc3ab4f5f81f205840a14f5d80d20d3c0aa4f5b88da1652701c04b1c0508e603082388e7f145c33f40bd8e7e02f27acc0f31eaf14540654f5581e63d4e28b80ca9d833b0404b497992de0f044bc4f5185e23be2743c7c70e491ce605e8e870e713d3e16f80ca8f931d643e44f4d82f6077a7a5c37906c93d2620b84c09d8b3b1405e4f47856a3a923e9c7c910721f4a7a2c2bf01953d0e02e80bd0e7220dc3928077000e3a9a7a0c2ed01953b1e37985e68f9702f476381448e7b02f439c873d106e20a439287cb00ea002422e4ef980d20b04065407b80f63be40ed4f3f86721dea79ec033012d1d0605e87410ff620643394f3b81ae141c7974f3981ca1a0279bc53101951d0e3a180bc9e6b1bcc1e64f33817a1ce441b872500ed3cc602e816702893cbe24a8edd80ba3b72796c73901793a9e7538238904320ec410868c9e4b01747924f2b9dee1e2a794c0d51e4f017403d4f25806e01ca791c16701aa0abc3bd4f2180ba00e425080749d5f0fbc16b477b80ba3b343fd877b046e004c0038eae9d9b017439687531d993b16762823a8f67205c3d9475b8e9e1d6a39dc019017a1cec38a47d18f721f42760cec10179383605e85251c1a1ce278fcef70e693c7616183e684e302341384f1b877a0fc278cc1cb03923a3c1ca8f1790821eae41d87aa9d63039414e8eb09e2b20bc3df4f138d5a1b62737c8410fdb20ec3f647a99cde1ea2417c831105d3c463a080bc8fc320ec3f04f0f82c20c72786c2f906391c8e1f887230f513c2e745831a9e130be418d4f0785de1032782c2fd07920e52781c0e31d4120f641f883d1d1d3c0617c83950f5220fc41586d88e3b038438e4eff80ce0d340aa4ef385f23bca77ec273017a1cec3c0477f906e1dfa77dc8290eed3be63b58ef790521ca2773c0611dcd3bd602f80bd1d8e052a779c31b1cce0e52778c83f0f511c663bb87191ddf20543374eed86363bae74586d89dd31e043c482d282ff011c0bf4ee7806a01ca746ce8d0db13b9606d8ece8e6720e43994ee390721e02762cec50eed3b560308ed49dc3039c04f4ec18e7220dc398477381a60a34169471d808a027a389c7730ef61c4c38e87250f9e3b0276fc73d01793b7605e87390e7a1c4c38c87250f963b0676080769db720a43e54ed98ef61fec3e74ed78f1e0b4a76ac1ef04713b4e1fe81de9da3105c2be84649d9f02f439c87130f0e0b4a766c073000a050a765c7330f1320e43c44ec98a26032a761cec301791d3e414874e9d8f1d3c762c8290e793b0e39f8e2b02851e3e38e878e9d83002422f474b906e1d2a75fc05f006e03540b38ea380e602f475187249d7b0fb416b475d902e1d7275dc4ab08a13aae75587729d73070c0a14eb785920da275ac8370ee51d6641c87588f8f20dc3e34eb3817a1d6439dc8390e753ac6027809e8ea31d4440b87789d5f050c0398ead8e963aae41b87248ed31da43a3c8390e8d3aa638e877a9d4f1dec05e871d0e813a960f782369d4720dc39c4ea1809a027a74fc0c107d537e63568df89d3b1c2437f47a78d4e10ec2eb85628e431c843d34e679cce1ea274dc1fb03fa1a8274cc2ef1d2f1c443404e95872a1a2c2db4e9382a20da2748c19503693a3e35686f89cab39543d44e8d863a3a2e416879590761e52741c6a91d051c7e417871f0f7e0fc2744c2cb07e13a1e38987d70a453a1607881e49d070c0c1964e818e1a1b147294e7f822a0c721bbc6c50d461c3c1bb86de8dbb1a8c38686dc9cfb1b4473dc6a30e1a1b6a73cc68b063939de711802e8e471c8c3dd4e758f820fca739c53b0b6d39c635c86f89cdf1c8c3dd83f29cdb0fcc1a08e6b8f761e7e41f879e8f2f1e5c1f9871f0f7d39a641e8e67907e1e4a732c2f70639398e04284b89cc31a9c182812d0659397e2ea86ee9cbb05041a04e5b8e1e1a8c1c386de9047208c3464e598a6219fa72bc10f0d411fae41f87ea9cab20fc4154e538d461b6a728c71f0f460d023f7c5b70d1a1fbc41888229c9f1d8c726c8310f2d0b8617982e10195392e16382869c93175426484f28c431a943104e478d720f0419f4e45803a00ac2274e438b1216040894e418646041409845978842165a71fc101026138f67188c310922308a71dc2d31c731dcc41b87869c6f0ebc1d34e278186389a71ac70b1c670ecc3774e318946122c6134e278be2389c2ca4e2f80d611e4366847682ff0194074817f010d38b63e68e2b902e1d42714c3ad060a0caa713c5f10d9217d2712c0c7005d388e0fa81f70d413886035851908ed387e03586db0d821b0c23f4e1d81d205e40ef4e1b8d2a1a6c2c94e198a2e17c2370c70f0dc1385e5bc86c916b91fce41b87f29c2b04040994e13817e0792708c6a30dc1383e35186bf0dbd383641b87d68b2f146426845918b2e1a5c2c84e0b8d52089c3134e098b2616443668e069c03106c7004e078a2a01ac255841908f138160328515095e11e2701c06501da12c40434e0189c237fe28984d0845b14542578476843b08b410e802e9bfb07e41434801907620026fdc69f0d2e0de412483689bf31b6437b882b1bef20fc41e4df5822206926f9c5490a9600ba6f8c687063537be17e83bb072537b60fc82c5049937ae57a85a115bd) (ReplayFast.packedGroup 6 0x174c2a38564a0c7151c2b45061877a0e5a82fc4450ad116660a886d10b3141763688366a0b71c44177867aa0b315142b35057810a064282ac2f707820d0220ec69b0c46188402b841d089d414e2a2856487630ec4377505186060cba827c5db1d1d41362228624a0971eb47268f0ca0931b440a88366a08f09fc71b50458c021962821c3b9074541062ea84c90b9140fe36881510b2540f6300903b887e188281cc605005d40de3738678a06b021425d5033858e0f9a818c7110ddd40be3028603005d3d0616d8f40a05b0ebc377502b9e2a0fca814c11f036d409e778875ea04b09fc32d50238c02188a810c27f0741407e17c8398881b0b8c206501d8a7616ea80dc2c7073a0faa80cc6c90e09405e03087cf1db63aa476f800f04714056047850b0ffd404e07180caa0231bb4279500f8baa173a806c0510141402e20b84952013117c7438076a00f03c47a94e2d80be15f441b8e2d02950f2e15883ef0795401601c80d7094201da801c6070cb13b0615883ef1e221ed41e5403f89b200fc76050019d0e01d27ffc04501413ff601181a49ff717a47fcc54d0b913fde08481a29feb17146fa4ff38c5a19ba7f8c1c90672050a7f7c10303453eae20c85891f553fb60d181a70222172276bced70ea53fae19a8ee69edf183c7b74fe98d961bf27f3c15f03bd3f9621284230d413aae3e8845c84eb3b8c13a440b9d5608e2202c40b080a1bba7f1c51508f13f862a285629fbf07ac7928eab046d3f76181832a9fb7147423f4ea181ca3a827ecc05302020c9c7ebc17702613f561fd83e29fa718043104fd18e323b527e7c067019519de33b86ee9f9b033c01980729f97032429a4f9d9f3a01ca7e4c5d70ddd3f1e1f4830b074d3f161618f549f8704cc09d810506553f062a287a69f7f104c22e4fbd8f721df27ddc10102b93ee611c801708bd3ede1af83570d413ed6157862f0cdd3ece28e858908f93ec6300865e8e931d2439a4faf8e8e04827d6c75104753eae28e84769eb33bdc3a4874f1eb201d27d4c2f907253e9e2eb85649f4b145423b4fa386361e543de83f08033051471580189f43145429a4f9f894a3c9a7cecf890e553e6e39287889f33039c27780a087ff0ffc3774f97805a11427cac4a91e4d3e4e37386809f230abc3178e3b9c7608e23a2c1450e961d127c7c57d02953e362ae812083af036c0eb4f8b870a0fa23adc1450eb606727c4c76d03b13e1e32f86010c1e08ba7c2c41908fd3e0e1c783e29f0315b47bfc62908fd3df6711822e9dd33bdc03b47578a2a11fa39bc6c90df91cc62968680853f0a7c04f41d7855a3ba20cdc0fd03761cd439887370e9e1d5c3b681430336075c19a8f7b871e0fb41f14f799dee01ca346c7210d193dde07384ed01453dd620c84529ebf3b5c3964f598242166c0a24f4981e2078278cc2ad1e313cf63e183f29e77107c20e86a09c1f1c1c7074f31867e3cb63cf87929e470ab41458f1983da3ba677482729e031c347084ed981e214d2768ced102ad3ae60b38eb89da31b441b2436b9df608da1b1c3630d320daa763ced908bd01ee02e807a9d8302247604ea780c23a9a762c0611d893afe3598f009d5f023c79d4e3183863c62389c0630e25387e0de8ebe879b01841e64deb8a06149241fc2b11d5d20ee0478f489073144476348378a123b42418c6a31c3d20a66f58afe904f06f47af482580d63d62411c1bd1e6120760de8f229037022479e4819894a38c203bc05d00ed01ce02e807280f3017403c407580ba01d20cdc08b033508de0308236812f022404b4273811a09ca0cec08b0339067e045819e88c3018c230445f80c6117a22ec06308b91196031846488c7018c231423d80c208f211dc0610475052e02f814a828b017c0a2414780be051a0a4c05f0291050e02f8142897f023c25f40958112025213ac08d04e9130604784c08db71a8c36d481782f63d72409c83110451e8e41887a28ec320ec3b0471790521c5a406c82910191dc641487708e9320a43a447ff906e3cb23e2c83710251f0e3e287c28f5f1f143d7479d8f8a1e723b3c7c50ecd1fc63ff87f08fc71ffc3f147658ffe1d92404c81d1011200e40e88028e3720fc38d47b98f72206a408c7b910211ff63dc87fc8fbb1ee43ee47fb8ff62062407c7fb101d1fe640b87f88edb205c3b6471590721c523b7c8390edd1a36413868c903f2094346471b903e1a3200cc71b00311c5e38b80188e2b1c5400c4f4780c23d1a75cc0fd00be3ae27b9c6c11ca539861d68e609c83014c72046e18d461b82116c06b0459188e3528622865f1aa419743318d520cc2126c06904991596353856488f301ac23c415b80ce056a0aec06702b9021e032808682b3019c0ac415780ce055a313c6a50c4d189635286248ad71a9c2b545678d4e159a2b1c6a70ac515a63538568865b1aa419643338d520cca195c6a906551b7e35186de88f701ac23d447d80d611f223bc06b08ed3dc63608e7a9c531aa47144e21884238826f6c0691bd90556033817b02a901ee252807a9edf18340174f6d82023b9e03381548e531ca4414878b05ad1e163cc881d0f091e2606b8ee68db71b0c36d42d58562036c16a47818f121e0216ac3ef05a93dae2b685f09ed30fb40f1447f80d611fa7b3c74f0f613d962fa85f71ec715342e74ea58e121c0a3dac7fb0f69)) (q (ReplayFast.packedGroup 6 0x1ac03284931c79456e8ad86e30ced45c624f84a91b99456e240806b0dde2f448ad849322df127c5d1516d8bb63e34035806700ca45ae5e791658aee23b240cc06b00ca20648b59165184545ae2488493186145a60f78ea6a2cf18bc8884ed5856a3b52473c5a10b36239a8b2c06b22a920f641e8f12a2c70604011801b064a04c28b0cc07091630228a7c069229d457e6138485183d457677d8238a2b701ac0328b83090a2e028abc6b3228b3bac7324bd1804e006c35386a508a5191e8ab849322b219544838bd11202193c3234bd1818e45144768bd1223617da8acc65522b2241a8abc655120e45648ab806b00ca456c60b849d0c8d456e2548646a2af1954483915722b3169c47051578caa241c8ab844511fa1944323c655120e191c2d685a1109a23b4096912d19fe225448586d11e26229441687951cc9455e24080c7017e01ac032853522ae4554611515780d6019440c5155894a12a46ee4cb5894a32d2323d15500ca01ac3238bc0a2ab124c0328bc589222f125e1c48b1785454e2ff8622a2a31a6c34a8594a29f0194133514d8046006c099514ba02a1c928a4c08f1c3d451e15c8f3ea28b1b3467f50ed8e2243b265bc493196d450e3ca831e996f01ac323c4a9196d190e32386950c8545062eb9052a27f01ac6d8c4a9092636c289ec4891b5144ee00884648e9306c43a45139a272343c0d78c70a27306c40d58c64a26f1c2437751358a8a417e2eb905e8deb1ab437a513389921962898c1eb2229446e363911aa25f0ef474750b9838642e2896c6c919fd2ed63ca831a97672ecc5de8bb1035a2eea5d9cbb3176a06bc5ea4bb3836206ac5d94749812a1d24090512ba24e301a894c7971e191c3e1bd8e0f0e1d402600b80072011449e247849b1b49449639287c708b9431e7928725046a1ffa7d1c38b1e011c1e17b8fa28dbf23242cd88ec8cab195436f8707018e01ac03385f7218e17d26d7c84d11da168c4644cff80d6019c2a285948dbf031c36191248cab36bc36f912722520e2c5e8806700d633fc24980bf03ce335c06a817300ce01ac67f806919ca1b547938d030e5a18c44078654a2530e1c36f51279b5e2f440b5884d07161b7a5e8c06b00ce01945e88579184936be033806b0b2223b2477c6bf0e0f1c1c72946df8dbe23ba6c2c57919c923be033806b0b2201a46d78cf11b0a15e436e86c111de18c46da46df818e01ac03386df0e0e17dc2fa86c3218f15342ca46df818e1b7c86391258d7e17da5e5c169179537a60b08bca992b37a40b3816d192937a6651816319a1378611e87510295364e05f81e09b1b37846c88d8d0c5a364a6f0cde91bbe18bc6f04de98c6218dc6f4470f818a01a403383630d8a0da4387830b07cd448e1e08e7122430fc488fc7c3108944763ca831ca23701ac0348646a23311740048074a22f195c31f43cb837e0f2a88ac2af1d4d1c4e38982389cdb070c0e28e6ca227104c242845ca22307ac887c2bb04713ba677487d8a21b01140708086a2170084013802d1be6159a884c7090df9441e274910588361342881c6cb0dfd17162e281a8a2030f4c2f581a8833f16cc0cf4f35839a0af479a50ff838603f40a550fd80be072c78850fb81c6027a87cc4290d4143de2e38596a1eb0ad411e50f380aa12e422850f1821a16140ae4ffb8392052a261c5d509863fea3adc1c301fa06ac0b0875aa1df112c02986248fdf0bf40ca87eea1db0eac37750eb8d8e1bf2874c54521cf1b443504757896e1d5c25d50e58da2164a871c5ff0c4141ae311862100ae41aa870c60104f2196a86fc6d10b1d110e1848127066110ce2198443005d43761bf80850319436e1e083f2a1b3087c199440b881601da86bc6c71d3943563f1881e9933328c64c81ad1889434e17b811906393d6e3668f5a8e83142c3a050d1905a1e547844e5d8d7a3972862c79d0fc9402e2ed85b6994b141c8054c6398c6431465281af18dd433e728884298c7318c68643b18d520ec2866c03300ea3c7c40d50cb8d660bf418e8f2d0681432635982fd077639b2863c6c30dbd31a60d881ab18d1326e409884288230ecc208470f8e1e1b7a631cc9b0362318a862c1ab035a311a861c6c90e014306756814283ff07fc10086a0a17f141c20b84650fa71f4c26050bd8a16105c31b8464a17718dc23150b981fa1f2a85bc0d301b62ed285ac129066542ce0728299014542c61ce81a2a15f1ad437b50ad81de032a855c2bf052a42a60f982869963321c01d8cb0a14f01240434a118cca2842852c6cd0c12190241ec83d1055428e233802e9f1b019c7c650a189ae1354624509fa002117284ec16b186d39be73785b69f1b01ac2c8434581e2038c627433d867a1a1c1a2404380863e3284dc2c70195426607c80fd18711f2e02f87caa12f015c01750958c121b3c350509385d20ecc848c09b05491e0615682d10f0209c2847c50f0c5a117a846c10902b9422e28e847ca0e314648385089873a421e16383e2a10b0e7472550839c9a1efa840c2c307d5104617184108dc30e1c370507f843e0caa09dc54d0b9504d609d801d026941f6300907b887a188283cc56320ef1a6c31050758a8e1e9a839c2c707d141c6210847888af088c811444d889a008422b506f8d461c34377506d81ce028a835c41b089d41a61029022a0cf394c34a8622a0cb) (ReplayFast.packedGroup 6 0xa54134514984c20aa289fc02f0626446e2a886a0a21f17745ad473981be1ce2883c6e50d01440680f8e671e1143d60f98622a1d30ecc81850bb905e3c4a85bc2eb1d2d427e02b82a8a0130b9c3984fff8c9e2dba7fec11d023e244a7f9c2230c4d3fa611186229f5f02140c44f9d820604e27cdc2e70d013e6611082a885cb0b941544f799e2e1bda50dc6ad0d66286a03dc0d900f53d6628185e49c5b072c7164e5b8a1e3fca63dc0ef18f5025e01e80969c7b124c8b8419f838e067a6fec6a721d1378e28790ba9bb70b0c8564dcf81ba37aa41fc0db107d20ee283883a9073073441c483780c620da3c4c0e50f11372606b90b69b630f047384daf81ce0282413c05f104d206e067881a87af1c2c1eb4da58e1243aa6ccc04d1f31364e1628dfc9b1f33f445d4d8b84c219f269ac6370e2533f6045808d203d33ee34c83a0996f0c2c1b24cb587163842648c6c11cb5323e34b8e5287af0f5c881473d8e7a000c008909e991b040400e802b08a645042284c7b880e079263bc0e701490b5614582d48e2740243894c5b83de43d2612c5eb0275308e0298138984317fc31f4c079c7a124c8aa45c5822217125e8c75102912ede0708ffe972b011c0808175026523c62a385ca91d71a8479d88e78c1600ba46dc4191f4923661ce82c7069a04240ae83e3203606a42a691010d92163a457c3e71fd20f8a446c51b0b8e17d2432c1091dfd217630684c70cb1216e033836106b23a6c3508429005d212e0f8824c908f09fc15048198cce148a3c4c2990e93014404f47458b3e16945a8473591c2167447641638c6e443a01ac03502c6124c033806509222f4a399c5d70ad11c9e2e381a489e306f406d87ca88130cd4844433b871e068a14fc06700d61644063829e866f3ebc3a6429fa0ca44b42fa4163806a45cc19b80350af2045424080c7017e14d4476806b00ce16448a085db22b100ee0e5857d028900d619b8067007600d40328115031a364a01dc035007601ac14f833b006a0cdc01d840901f2058c035806922aa12a46c787890e4a1d2c7f88dbf07fa3a12204c06b00ce212a1c4c25b0c450a7e2038e12833712845d14035807601ac01a84a91ae100d601a8818812b175427b405b837a0354446403580b606f401d833700ce01ac0b680d5006a120406380bf0a6a134c68084a119f601cc276872718b61ccc04a405b80760cdc0b680d5006a120406380bf00d6008c29a84d3053e10241c484f100b6175427581a52272066c25087450e6a0254647474582da035401a8f78833703140358067191633ec69a809501f2066c39a8db70e9e3fc202dc4d302da035401a806b00b619dc3a284a100e61c943938733012a31ec6488c8b055e138480a8c8c8e8b05b401a8c8f1b32025478f878889e3120403580670d4a2f445ca8ba3171e03e40d88749085a21921c4c0c7017e120429a806b09da1394277916f02da035401a806b00b619dc1c482bb09e212846e4914b00e513c615d816d01aa01ac02d8ddb1b3240547cd4409818e02fc2408535007601ac19b8069081231dc2768d8b0942363a204c06700d601a467180f9018e02fc29a84d302da035401a81b1012a3d6439a429f853e120406380bf0a6a134c01d833702da035401a806b00e61c9c39980950952323a14fc0bf00360a7c05f801b229e0b9c04f43899b9e12846f1403b80d6019419b8c0711e200ea04ac1b101a202520f0c6d106d900ee05f803b0b4e10240f281e10712241a204c06500d6019c5e78165022a0624426403b80ca01ac08a8023184600ec0d28bde807701940358067179e059408a8c2300762edc07c8b83018e02fc00d81c3028a1d343ac80a1013e1d1442384f108122364475856b032a441c610819f0be23092204d14111b6065445783af0dde102470944f180d6019427784f111cd211e42e914110b51d16032806b00ce2f3c0b2811517e606240d58846807701940358067179e03e47fe8bdf03861d1401d4c23a0ca238201dc03b035e0482478c06500d6019c4788bce982f18845e1c69b0ad12f0688d890091e315dc2d08655120d239e60b8c230932309a446c1671f391ff63928072812f0a3404b46df8bc61ff43aa4383866a3b1219bc481018e02fc19b888d07061b7c27585348dbf01ac03286478c8e301c24f8da48c8f124c2428c048707223419b86470bb63e3424080c7017e019c03285350bae0e0c6d786df03120e247094383866e120444680c7017e14d42eb86470bb63e34011801b229a04e41c186df89021b7c47388d8911b0cdc32385db1f1a2f0c8b9916d090201ac03386df093e12946e58cfd0ac215dc46c4337996a124c65a806b00d20cdc2548d8e866f32d40358067066e212e2548d00866f2f0465a806b066e0cee2548d98866f32d40b582af196a035c32381cb196e176c7c6877b06760cdc254857710960e2c1bf88f11d1a22326c0c0d7055e1ffc3e58725000a01ca65bd13f196b45ac3234bc58922127460b4bc180d601946c08cb5178a2f0265acd81196d2f0e0358bc3092632d25e1c06b00ca2f0c5e04d818c8e456c40c806b22d636c424080c7017e096c8b18535092601ac8b884e1095201ac03480671bc636046c78d011ae2376c28882bb229145ae2ed8f8d00d6019c032916b0bb63e348bbc57311d945d624984a51b59456e8ad8818a2e7))) (q (q (ReplayFast.packedGroup 6 0x4b8c33f4bbf992a2fb46f48bbe8ed31da4090511b8d9a446a977cd9325c946168c28286a5db1b9c33d49c387820ef44e152eb877a0e52974d2c121cd4b9e28b85f6a5cb190c9488e20a1cf15348735217a522485a971c2bf0cb54b8615f8286a5bf0c1419652dd82123b9a96dc41b005d4b6620d91a509a11ede55b85a7158519c633887b90f6d4b5e0a2800d0ffd03e607c8144a413482454a52d5884e1342966c15706d1490e35292cd0d4a4b1492147978f2e0c6a969c067005d486e90d85cea5a3147423c4add8d724152552cadd07762a92967c3bd07e54b3618190e69da33b441b152cb9fc619f2796d1b71e5a415253cc6cf25821a82535ca6b14f1297e1de8a5ea593106496152c786d2043435052c58da2446a961c307061200ba960c30d25813dde0288f76a5830c3c01752298a2e14d26c0d22916252ad60308d8094f32ad41e48a78a57f40cc1b25227a44e2d4295ec58b03114aee21992b98da2154418786a0a56f4adc37b52ad96f24ab45a952b7a2f20ef45324e938da23a4a95acac71e12291a959c15106c54ac634f83649ef30ef47bc839694c70ef41e08a62a55f2bfc57785a715bd4ab62d38b22a5570ef41c94933877624ca954cc03195e05b46aa52a7968e17745a452a592a64a8e2ee894c8e7b018c39e52a18da61a82555caab079229ba535c3c1077a29aa94fc7a310854a7608281070d414a6e08586a0a533030c0f350d185f20bdc53250bba1a23c4a52ec6d91e26297237ad0bb0de90f461e880caa52f006c013806500d6115425b52958a3a12e2949c3190abd4a463668640a51f3b9c2ca528d8d2e158a945c0c107d14a261208368a50f106423d52858d9e1902941d26706554a061e083f0a4ff210c8bc527da23e1bda79ec3c11e7a45e293dc3df0dfd49e64aa92778b4a2d624fcc66313f149d636686a111cf18244734f6188763d82322c60b0c8949ce2ce8b5ea4e317744ff50438bba410a937c5a512b549b621a8568a08720b441587ed1bee410c2db526b86e63c1a934c52d1d313c1e3888f06a4cf085c112802ea4cb0bdc35c8812a46f1b4491b52638a9e4252930c709237d497e3848da50cf63f1433c525d8bde1bf292dc2f10a6619f292cc5ab0b3a253292bc6b90d7a2d7a862d0c50abd435686a855e9cdf1adc29e85dd1cde1be292ac5dd165d494e17b811d063949461c086dca49f36c473491b6a107420c18e51818a3617c2293c527230149361c08e0ea4973f9423f52498b261654923c51d0be948f691e8b190b3e24f2922c0c30bed490e2a7821ca48304340ac51978a9e465a91fc54f0d4148f62cd85a9129948ee2198620a0e70e9c83983a2a47311b425c46458486191291bc3791d2548d6236919ca46716dc2ed8700a4631b3c236864483c305440f0522f803e00b4227522d8452189a913d22712b148ae2d392298b5624f2913c5a91641489617b86b3067d29763578a5ca4472da429d8b50a443294c90fca330b4e290a90eca870b4e29ea90dc51b0bed486690583a0a42b486c90c9214a4372d1c5a885a1162548662ce85a71631485e23b8642a42b2c842cd8b5ca4271ab435986af1545484690583a2a41f483c2d285ad1631483e49e85a11299483606185f0a4170c44189802ea41314f45465207819217c21e9c70b07a61c0273cce790b6d481636782490bfe190273fc5370d1639fa890d1210ded480e21f90e2a403094c3214e7f9cfe15a28ffc71d096947f614791b691d71b1c47551fb888a18828a6c11903a645328fcc2570c8547de367860b0d4147d62ee8b5ca39b0c2c8e68103074d43b635385d721d947ce04284b4a3e30c2c6fe4dcb894612742488dcaa3df17745ac51ed8d3a0e828f5c5a116b147a62e985470ac641948f3c41b23cb015422851e3822a39928f0c6050432188a8efc5470ba6158a8eec6050436188a8edc6cd0d4139d63b28e74a3b30c2c1ed83a0a3af045483251d58ba6151c02b91d380a615a2821ce8f0326410a38fc71f0db147461f483a08e0f0f04383517fa2fe163a8e7c05708a5473618581a5074d472e34786910c7d3f1e0d28fc70749472640787ce8d770bdc35d871aa073189c311844920713a261dc8e88a38f46dc14783f0a38b1b3c1b451c38d8639ea7a7c2f11e9d47060e98920a37f14b433c51a18d5e46828dec04f014d46ee165867ca37308348dbc2f7063543e621390f8a36b1c3433c51b3a2a6190c127867ca363095433d51af809e02828d5c2f7235546b616582a0a29b0f048a651ab840a0c6a8d4c26d234f2edc15451a58a2619fa8d1c5550342172a8d0c64b0db1467e73c855ea33b1b3431f4f3d9e7a21127e3c1a51f8d33ee67d8700a33700d446451999e260bdc78551978d921a828cac1d312a9464e14b867ea313175c8c45191963a16b44aa518b8ac6106c8c5802ea31f106c2b1518d820604c28c5c1030ac946262228562a30f065480f41378056008409b5185805206a28c1c68b0b75460629780caa2ff1a6c31f517d8a9e00ba8bdc2e7055145e635c83c10ded45be1ee916ea2e71c2c37e5171823e45aa8b7c6cb0e0945b61de8f131caa3ea28b5cf0d1d173a2c78951638d8e1922214c4290836188287ac20121e942ee85d8842a2b705442c851598d361a542c751559cd21bda8a7c1ab07e545363cb8e64a2971b0c2c7429584d6) (ReplayFast.packedGroup 6 0x447c86d4c9d9896329c0d68c9ca6c331b40d58c60a6bf07bc2878ec6a6bb06bc6854bcb82e62f2a5e4c17302d22f229adc0fd02894d6630092e31ea94d5e28d9104a6ab107c2284f2b83fe392a168cf2b05a133160df8cc4a6a712ac46d4fd782023f5a9a8c03300e94d3e086815ca69300749a4534d85fa0e5262fc08d0116317a9a5c61f1f1d1e060f6828b0f014d260158450a68f0584622534581ba076299ec10902ad38fe0238e3ea6771464210847ea5a718bc888877d1022194a94bd01708be48e600891a5802e3a9a8cdcb01136a074c4ad51778a2219d28b2c05f00c20d0a896c3b305c60a8238bc74f0e2e14fc07c511d8992403a889c17702b304040ac50cf8ba6309284ac151031d415609683329ebf035c7af80769f5713fc2914f8f80ae08ba7c6c24701953cce961802f02460cb2796c3ad06613bb604292389c27181c3504cff844e408a64dcc9b0df133c628d84d099df1a7c34c85928feb24742d589fa8eb31aa484a419d8bc606743ac87f499cb2b3c1e48a9699c7175c27d4cdf8c0e190266dc26f1f5133568d28658992f1bb42b24c91a0b6263a5e7c5510b292f06388867a92170ecc1758711081d241e02b92da9203019c9088109005d23f635c8f2c91e31ae48678e7091db03c476448e180ba3cca468c5010af2444a464c0ed00ca3d4a460c2c501952296283841708b922562558faa84030a1c100865890f3072c7c7484d81ce144c27280a10042134239ac6010cb505b60b687bc8e1f174c478469381ae01da32ac72b00e918d6303902486fb38ac0a2429f9cd23c320b6c7ab0189031e08f8e64818b0be41ca40278bae158a00dc027114a031c47686d1018a241c035806900ce006c01291510b2a33fc349869f11c24b4c1bc85ab1099009e06388ed00d601a40328035119218d425c84b702da14b4133837d1182009c44a8227064e0a7c94b4027840a234406388ed1f1a176c013801b249e242c89684550446199c43c437d840a00d446480c5120e4cec48086af070a0df4426889505ee16ac470843f11fa192c776463580d20194135816d85ce21e401a88c900d6019425c852d0cce2342063c16d018a241c2b68629006a2324063865511f9031e06289070d621c3c31a88a5018e225417b806900ca3bb4102820d04ce0b9c43c40c7818e18d44528141109a01a4032837f04d2089c10f88fd0cca21e2387c0c5120e193c464864b11fa15b4314865580ca009c39a843f0ead18d606289070c6a0de432a46358c6a01a4032826b0ada0b9c43c870f0cca23f2387c0c5120e4cf48cd463580d2019c34e869506d10efe17c871a818f0314483806b00ce031c2d2884d0ada1cd42d08c910d6233bc1c283bf022a18d21dfc84d00ce01ac677837f112a0de445282f7070a230406288c900ca2f3c4838c97063a06043c9879d19aa1e7c41a80d506823c9c1df83ef0e4a339c25b8eb504b610fc66d88fd03d6468411c40c79922031448386b1018e1c3c1c2837906fe2304452889505ee15cc31a8115063a1e4c3ce8df7106a36c436c890b0c622f0231ac0bf00ce01940f28188818f03144838655018a241c2b6873500ce01940c68115031e324406289070d6215b4063806b00d204b444a8e1319be229417b8e650f2615cc2b78cf10e3617dc2fd863522c6240266fc06900ce01941b1840104d53246034806719be1c3c033806b00d2338c06289070d6215b4063837906fe229444a82f706861e843ca831d022a15cc39a90650be23392387c0c5120e19562d2884c83cf174c37740c580d601a403386550bb603147c688ed03ce15cc67140c5818a079e32a85db1f1a4592062c6550bb601ac03380c50b2245da062c0c5109a0e2c035806719dd03160628895070201ac0338cf319de18c40b6d33b1201031638788a519220e1c47788c102be02fc0f388a505ee0314033806512160fa435c83c120aa2f3466987a102da4472648c06b00d2019c032826919e6383c6778205121618c435c89011e5a324446053438e12440a9a0c2fd07760cfa99fc71105d619ea99ec621087e1cd2810c3af20414cee03580690c854ce6812827f23d94cce0b09332a66f1c2493d4f618bae3d8299ac70d0e61211e1d78846812f034c04b52df875a4b7a863c061218d1d0604787409d87017c7614e6d837639b2760c1bf1d814b4e36892c706d245549694ec78c6e3b1c0b15333837a03e2998c7790e5601cc0038238a173022c85c532f85ce087c13646098c1211da996c047010d41fe1da907ea65714f40ca85b6a4bf497c86b53298c4247842195327823e3c32992c3b50ddd4c8e7488e4f9c9e3c32815d02b0db14c861ec80caa107420c967531f810a05440c646498cb6364c324531d82a6454298dc1530b2a4c669688592a62f054c1b4531586ce09441b652c5a5824b12989c14d06d14c460a8903f0d3e4172987c25306d1467623a919ca61b1a5c34c8112a6171124916530985be19f2051c0e101454c1e30184390c41113e31386230c06113a982c44b24594c0e12a836ca6030d8c127862325ff1a7434a8366a5fb090410152fb848a0f9a97cc53b0abd248e1de8922a5ef1b440a88594a5eb144c29a52f3810209aa978d21d153547d62a3854b03512c268fa8b68954b2a94584523f86163a4a8aac6d1247d425618190949bd30ef48aa8f08992b)) (q (ReplayFast.packedGroup 6 0xe40178f3b18915016622834f186d500e3188c52a80300dc65253ff82ba30da9fec50518a9101e2038c44a7f715cc62853f981b201da0c2c18518894fde62a8e5b27eb310c9f9c26118894fc606f8524a7df396c62953ed85160b4a9f5c34f188947263168c492772121c84791c90ca54fa69258c4aa7cf0d2c62253e58de219b462a5169811a45a29f1cc4127c3422461c47fd84763b1475a80030ff94f6646493d89d7b005c0b148c981be0aec2478d34902318bc1578fb50cda143c28285110de2312c6278c5100d6204400381ef18820b1c80388c918762ec49f0807704761cb419a878f1d7a0fa2408c62f055e3e4411c877d10224d7a9f0ceb50e4a4f7e0b98f268e3318bc15793db001e1c6411c53db855e018478887fb0cdd2e66317840b17314f665d88fd184be31123edc62f01760abc6278e5b189601ac28c87db27b6311c9ec909b1fa231029edc1cd038a31442e38c388fb7165c26985231f6a1fec3ed53d9989e396c625842100d60b2c1188b8927b230e40dd81c3038e30ec61b8c510b12170c99d93db02ae056c00e93dd8c0e29e29edc0e902f609aa9ecc62f0176171c62881cb186e04248588c411daa1df49cfc7dd0a4921964328c448817000c007840a9e87023c27f8f429e7f30dc84e8f3e9f7b1bc42fb4eef9f7a08e272dc2b30c5a140477782b301be396c169862d091a20349afc6650ca5396e1598e5b0f0d446662182b301be123c69a8c3f22324d761288c44a233310c629848f0566037c61e803700ee1c9472dc7c51cb542362488c52a003311446cc17d0f07124c5d841558f0630ec0aa817b021230e40e28c4707fa078a3c1c1bb038206fc61c8c51188e4b74846815f02fa15b42c48bb11896124c3c18edb1dee44623c1d08d0b12236462092dd0f06400461f82c904a209541c28c3d18860f8c0f6828b071e09c2800d08d0b1223646208c4b25ba05f45d884930ada057c62a935f1bc60024800522b82c6312a913c17d1889412e31b84130a1e1192108c1ed051608441388d81a096031264ccfef0ac91cfe38480cb0e7e4422582c2f10d0203b41364ad98d961bfe38483dd0dfd2ac69138d81245616b44a549479562247c333894693f319944fc4ab18cca198c48c4aa38b562d3253bc2e7273d299e9ae8c989387270c533866514d129d653b8adb07762a8a534caa1160a0eec56c4a678cca27964ec8a7507922ac24ecc3c1077a299a4e2ca7707820ef453449c3938627144e983c913c9270e4e189d10776276249dc5810b0e3a6a499c923126624ea495c84b04d9248e491892aa7af2fb40b58cd0a7ab2f2c6aa4aa5923a199c4a24a6b94d62a92649ca7307922aba578c16b02e205cc6494a2f9456047c4c7499395e2264c08f8a2e93ef198c4fb47f58fea281a774d2c120b932e67748cb909b2313a774c4dd09aa31325d6c0d91dd22eb29e9c0db1e454f4601681fd0c4611529e7c50109161492866c05708a93eae06790cc8273015409c4bad89aa3eaa5ccc2bb1e852e5e5cb862f0c622eb25cbcb990c5a2e5a9e6c0511ee93c7e78f848d094e2e0a492c5bf034d248e4918924a797039c2779228a7930b9c1028846a65b0ef41e08a6495ef03b499649db8cca276a52fc3c114bd2a2e5458ac707762bca565cacb15260eec57b53c58e1a394c47793c523694f1e971867aa78b1b0c973535794663c3455b49e78cca198c4f349c78cca271a835d06b0899139e27385bd26ad476e2a291daa7870bbc13653c1849209aa9dfc43f1fc10ec638883b0994f329c6d853bd85ce19ea9ddc6990d3a18fa89cd3610499420e17c9082985318c46144c9da27232729dccc3d0c323122206c3b308191f2641b87c9033d4ede36386070c7d3ac63738f9a8e6314b437686e7087a13ec3138eb10e61464e37391930cb54ed6016802b06294ece12482e704ca099c1bc910d25da0aa29d8c125029e06325e1c5d7088a2f0c82653af8586032a9d6c02f034248429d5c60120494ea613f83af108e4e9e15380e501414e96302821b20994e7e1da821f05411cde2f58736a4fb0ef493e92ce822f0bec08b831c9e3f2e1c9cf8bae90373c7c40d53a38bb641029d0cead028d4e7e2478baa976b20045da86890c394e7623585949d0f1acc77591b6914b3a1c452539b8cc625229ccc66314754e5e589811f132d13b6276900ca72b17f435d53938d6640aa9c8c5ef22114e3e2d38b4ca71b2d4408f89b29eeb1a943538f74a71716ac4ab53898cc62cea98fc379263d33966728b72a70f0b7c122826aa54b4a944ad538588ea16428d6c26f23594e0e94e802ea7031a9c1b492c71bfa055a807cfef201d3e5e00f8f96a4bf006c92f537f822a414a962d2c5005d4df61328267010a0e329bdc51b20054de63638640a6ef153496a537581ae036c06f8bf485a30b4479253738a8a4bda0f3c6a703cd4dc637682a4814701140514fd78a8a414c2b180551fad4dbe2a2903ea6d301542b1472787920bf41c943a584fe0e941d0869d021e1c9c32f53618c0e196a9aed36926ba4d829b6c78b05a54dae08181070b953f761b78fdca6d306c49b053679b3618c46c152b1857208ea024c04902ea0404129825f1dce3b441918130960f1a5c9584ab38c624a5a53bcb0715660f2453b4d358a1e34d29b2c51508f91c8e6f783bb0e454d8e2eb856a994f) (q (ReplayFast.packedGroup 6 0x505437990b922ed0e0e913802b1fb6312c62287d3187e18dc03081091872022c85c81c51dbe3bdc76d838302b6057c0be88d928722ec21c1c7d3187e18dc0848c39011642e40e28382a44f042c08485110a1e142c6288c4b189a390c99d467598aa1f4c61f80610212489c36686c70cea13f428893b98bee314233ac62918aa30e40e2808b21723c443fd86750de63144958d37b0bed489e086810b1712384a3e9d3eb0fa53b7628793ef1762123c76e91f98c5a314a3e9c10d021600a45c4824d0fa6312c878c63b0c7a1a823e9c029049a31543148109187242e422c91f9030a2ec43e99227038e314428d8517189a313c87891188fa7143c06c8c4f0a26145c6268c5118a6105c2d984950fa6117a913c1851762315428786290116489a8fccc550046032c8fc8bb127de03b462751f98046032c0668029049a31542878629021230e404590b923f2489e2498edca3f3008c06581bb18760d148569118a17342e462a50f198960934127862923f230f45d8940118a542e687890b8a3930e7461c5167804603b47ab50f18566508a85ccc3f21330aec62a4f8d8dfa3b4e34a865890cb057c02e850301b242740b98865188a30ec61c834d07fa022c0ad856d1da603bc9458c430de23d643fc80bd1d4f0acc62a40b9817207340aa834d188d21960af88649caf18bc15d82390efa1f748e440258c1600b40148b89004a30dc0ae90f108ea1b342368e9b242d00963148025048630fa012ce5701b207a401282bb1d4e02340478c41189a0afc0f98519187a0d7c0658bb101de30ec11c81671d6a1c947924ea78576141406c81e91d4d395e01281cb037a07246288c3b188e14746ed4cb981ee068c84c4b25849e30f258ac505057a3b7a4f6c48127fa4fc21becc3f03d6312c0b1877d0fa227b49fd815f06fa313c06c8c3f189607ac0b193cf0ef927b62878637211a118a49fc0d502e601d227ac77d1d6a1f44392845f001201e21bec5170422312c629849127e6314c6258c550c5a310c03280ed01960aac1be88c104a6091c62082a3187a0a2c4f6437d98a6312c62a862d0a1e03a461d8c4301b630fc3218fd1252e24fc13281bd02fa30da108cc5306fa108420c8c49042213d465c8c4f09322c2a108c37d004203b40438211244e30da108c37d0832312424e910b00ca147407680cb05560084043842501d204f40c5825f07164ee43128b25162a167462a80e9187606f412c825f187e30f4108916686fb14740748c3b00ca4b4423b856d0b1230dc1be8c3f18aa314c72b893b189e03b47c6493b8a0a24ea72bc2ab056642e249dc1bd00be036425192d70a490df649d837d189e14740748c3b1cae0aac15790b986be310a72bd2d10c52147423b856d0b1230dc0de8bd1188e03648b490b91882395c61c493b86fa24ea5e8c33917a24ac21bec51d08ee16241be8c54a8773aa462d437d81d230ec61b81bd06f950b607480dd82d230ea06cc0d901ba50b2a1cc0750012117aa1bc579186d50d67568f26a8670aec5cc5431a13a2ec2a17c0db01ae50b661d80e9176150ae15982d6a8531fe43e654278afa118aa12c1851761508e621942184aa31129fbc06b0196426c15582c90586310461f8c4303de4f6411c877d0f723ed28e4c4fd0a2a313c25380d90a493f3e0778fce8827312420991c8a7df095c9f78c4281d303a40c2c259188903a6a1081850096314c07480871c0612b462793f7189550866298c3f18aa312424e8fd125a730f49dc92d29f5b3eb40a453ed8902128423c841918914f663178c549c73072402f83391bc23b7c77a8efb002608f26f0c00d001e378206fc0df05560b241638c3f18824f6461e8ed51c724fb288ac08d03de4452a0fc2ab05820b0c61f8c4703de0ce411e875121fd50767bd81daa83706f40df835b986e0d6c62353cf8fba4f3aa0cc2ad27d9505e079893ba7fa313a27fcb8909fe14042818c4d1896314449d933a9ef7057c0b382d19dce30da138c2ad05160b447bd8270a7ff15b42be93fe8faf12a406b87250fae3c9c0b98c3b068a140c9f854118b12314272bc06b1cad3f567ea8c44a7bb31141288c3c9caf0e742e28b8927ba313471085c70b0e06a432b8e56a7bb50441ce85c50a3a426c5c480cd00be13fc04780bd0eda05a40ed83ed2162422400e802b27b95046968802b21610df62b682bb01da0df4625851504225044a0ac62f18a5084603287750ef23b8c3b78e2b0292051419c800501fa3114623825f213630f40658c41058608446215411a222503e7e88c3c802b005400b81450ea208e21bec56d06fa03b415d86370f9e42f48258c4d1892144c27085348f9f1f343e78e2b1d520514763c01304710df624084af0962312c62484130a1e412c76387cd00260df296bc7d90fae1d3c96b435f80ca03ac0654357811a0adc76f422d82f2503c0bdc17b188905e60a88b8902f24ff46279411188e0d5c1af822d28275034625422d9fca08b2a07c191069e30fc5d8815102be0cd405884fd171206441a98349069a311ca088c4f0a0212946258f2724961c94314940ea82305440af8335016213f45c49227176206441a78353069230fca068c4b24963f943148fa5095631246298f210e4a503e75a92b0a81b143c62a540b884208b2a04cc45069e30fa84bcf3b212d501e0348b891e4a01cc61e803103e2) (ReplayFast.packedGroup 6 0x42e4015801d047611dc23c856d0c5203746278147176203a48b380ed1876021c0de824702be3eb461f4147847a310ca17802b047611dc05e909d028e38ac395835f9f2a314a11ec0dd189e00ac11d8479004603cc7a2936081bb00ac11d84790c5211dc05e8c37217203641af8c5101ba2ec43a88147213a129462187531c563d44754872b187e01d4003823c81bb03a406e82108ea300ac11d8477017a051c715909d094a1cac3ae435f81b200ac11d84790c5211dc2a8856d017a30dc85c80f71712072c2818ef50116378461c8c3f021e43c211dc0bd090208ec715872b0ea22ec41af8c3f1ea2310c84e875da85e3c9a2f3c4ab213a314c7908c4886bf1d445d8823b1c561cac3a98ea9090242e434985e7188602c41af475184761d543ee84af189e27b462193fd06bd179e24090b90bce01da349c6930bcf001c11b423b817a30dc3a880bb039606f46288c3b01d22ec42f38c3f0476051e05e8c3701ee15b484e8146847742e4015847f0c5208ec62a877d0f723ef433945e7815a179a3a8c0bd186e03dc0a1840ba85a50c21c8c40b1d890d7e05e8c3700be42e407b802b06be0b0416182bf18aa30fc6238c41039202341c88edf01b2313c3a88c530c5e316c75484af0ea62ec484e8ff08ea311dc23c856d0c523fec33ac75118b50d7e05e8c37217203dc01180cb104a0d7c06680ef189e2ec461d8167037a050c7618e2b00061cac25280748bcf02f461b80f700562e240e581bd0386314461d8c3901d23fd40878bb121e211fc23c856d090242749d08f268a4f508461f4505988a09447918c3c87231d3c77d814b1f02316a1c1c6290cdd09d6126847f066a15b487f415b867208da05ecc55017a056c62182bf0582310461f82750eea0e0c3148ed4870709d43ba80bd02b6310c1608c3f057e31040f7922b017a056c62182c1187e042461c82c3188e0afc620839102160ea4064802b08fe390c80c8c5118a61bcc3178ada84eb042461c80bd02b6310c1618c47057e31041c882c1187e07bc85c827482b7179c625815b187e14145d8805d021230e405e942f07060324060808b217200ac123922708fe11e47888edf029e12043c78ef71e4e149c0b983ed03be30ea2f3c15b187e14145d8805d021230e405e82c9188e50bc1c180c1011642e42878f110f1e149c1f683ef18763d346224527a85e50aa282c109187202f40ad8c3f0592311c1628c410722311c0748c3b07de50bc3c082531879056ea178383021230e4045815b18a214442828bb1282a50bc29345d1a85e18dc293d131281d14161c184bf098312a462944bfa866314a0add42f217200ac00e8029097e1414287850b244e313c6258c4d0c5216247d28895281612046248bb118a6401496987250e5a3ad43c7880f04760b4c3298335051218440ad8c4506fe08ba25fc383285e1c646294383817a03240608109187242e405680bb0376071461d8c4701d20b2462a8bb1187e0554625819f892634d20aad3f718a502f60848c390056008c3e98c3f02aa032c0668c55017a31340cf8c4b070630ec0788fcf188612fc0e38c510b1211dc24087db18a512fe011815501960e0c61d834518aa3f3c6218505019a1f4c61f81091872022c25f93da8707067c6258c5500460554065802b070614442828c51189e16242998fa4897f31543e99415187d0e0e0848c3903761f4c61f8c55282a1f4c61f8061021230e404590b90046055406580cd1e221fec3378c54833f31540118155019603343e98c3f021230e485c86370a1e067a05ecc550046055406580cd0fa630fc0848c392172142c05e8c4b0c6e067e0cf8c3b037613020cfc0cd01d20d14086c48b1a6a2ec205ec19f02aa0434085802b171202f423f86c71c2502f60cf86f118aa142c0118155019603343e98c3f00c2042461c808b021642e42b68e4318a2071c2d980bd0ff2179a0cfcc550a16008c0aa80cb019a0e0c62387d3187e01840848c390116042c85c80f70a4e312c25f81531c860fac628838f038e3acc0cf44bf8a4e312c62a850b0046055406580cd0706311c3e98c3f021230e485c80f7005611fc31484bf2771149e62a87d3187e18dc0118155019603343e98c3f021230e485c8507098206ec61d80e9068a122c3898bb08983423494b44bf80c2022c0e38ec5017a0cd43ae83eb071e067a20ac34d188905560aa87d30212043406c8c4f0a2e144c2e88c3901b2313c2898c4d0a2e31442d9851518aa190c61f80d9189e1454625863716cd055627e8383188e42e420a8c45069a055220ac4fd0fa630fc03081091872022c85c8f111dbe3aa476d8c55082a14642898c4b189e18dc75e84fd0916117a20ac10918721f4c61f8383188e313462a84fd011642e403087430faa3b7c77b8f110ff6411420a85b318a2147462586370cdd105627e802b003a130425f8417082a134c6258c490a3a14542288c51189e12042568bb110ca3c9a1c1c10918721f4c61f802318aa0e0c06680d90196313c28a85170a26312c6288c4d0b6615cc85e942910710e0e62a8109187207143e98c3f00c2022c85c8675244e02f476f87f91db60e0c2b68527189618dc8d284648a4f15b40848c39038a00ac011858918a21bcc41c8f590b6216cc6278c4d1fc6149c2cb4383821230e404590b9038a1f4c61f8061244e3c443fd838318a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f45d880dd1896508488c435781ba312c05e9436847b03749f78c4a8423044462881df01ba312c05e8c370046313c80385171876032c0de80ed1762059c2bc811118a2051c61c80dd189602f461b90b901ee1f2c39e808f0912313462485c71c01077e01180cd01b2032c28b8c4e8223077c61f8111285e508a088c1471872176c11e8111066a00a40ef8c3f059209341088c41011a315431480bd186e072c06e8c4b0afa017c85c80f700461f2c3a18edd0fa2313ca1388370ba231349a388ed18750846844901b0e1643aa088c1df187e08f416480bd186e072c06e8c4b0afa051c61c8111021e42e407b8029171221e43aa87d104223bd4046808f0022310462684650c52093432b835d0d41084606e8211189508f60ef8c3f01ba312c11e8357285e310c160821198aa47e41084357988e117406e8c4b01ee02f461b823d10f21d543e8874f03be30fc0e5857d028e30e4087805f217200a477a83570022310423282c50c52093462a836720ba1b2c37988f288bb08f406e8c4b01ee02f461b88790eaa1f440ef8c3f039615f485c82550ba2310c22e942f00223bd211ec1df187e02f461b81cb01ba312c2be90b9066a50846218c45285e096412885d1176230f401b80770e5e08f447087d10c5244ea2e8c2590f05077e0ef8c3b0caa310c06e8c4b18aa18dc05e8c37217231142e880d50e3117460e5857d048d077e32a8c4301ba312c62a86370cea02f461b81df0ba2084419a83391faa311a33ac0dd189602f461b80f7057e0b0c6208c47067219d443c41df98aa195462180dd189602f461b80f7071e077c1618c4706723cd47b3887883bf195462180ef01ba312c62a8637017a30dc0e5857d2172008c2e880d90422313c19c88ed188e311462683fb106e077c0af87ce8e3309845d84655a85e174605e8c3703960374625857d21720e0ea01824686bf03dc84e87ca848f405c91c8464828f31540a38c3f017a30dc0e180dd189642e431b850f048e0e0c621942f06be0ce438c8c468707091c06e8c4b028e30fc31b80bd186e0afc6208579283d091e06e8c4b028e30fc31b80bd186e03dc01182470706033406c942f0422032c6278c430672145c2898c47188a314462683fb1f061f221c1c0dd1896143c0a38c3f0c6e02f461b81c30116017c85c8f110e863aa43e8835f0706310c2e881631762005c003846502823a8a1c1c0bd186e051c61f8c4501ba312c28781c32172022c02f8f111d5218dc12d911118790d7e06e8c4b0a1e02f461b81c32172022c0a38c3f0c6e3b12123c0dd1896143c0a38c3f0c6e02f461b81c3011642e419a8ec50423037462580bd186e03dc01180cd01b2032c62785170a2631447168c4c828f037462580bd186e03dc0118029028e084406680d9285e313c62182c11df23d54126851318aa314419a8c4d18a618b47164211842202f461b81c30116037462590b918aa311412c8c53176218b4797421181ba504a0a3c193017a037498693bb0c7e1a6c08940dd817a30dc02f82111712051c06e8c3f06be30e40e190b90116091c78887fb07063152123c14701ba30fc1238023019a03640658515189d0d7e087811121e1037632a8bb1028e18a406e8335017a30dc19c8775188e311405681bd038604fc61d8c3907fa42246208ed51d6a1c941af4775817a30dc06e8339188e42e40a3862904221c6419a8c450eea310c1fd8825189e03641f4805f22d231048448c3901163c443fd93e48eeb42e4a178211028e18a48b48c41017a30dc06e8339188e0cd462a93db0eea022c1f693e08eeb50bc9ed82d7001e45743c5471985860b1c6218c41285e45a232ac0dd017a30dc3ed87d3028e084405e8c3701d230ec0de865522ce313c06c8c4504c2310c629871918a9195631482c3048e0b1c6218c3f188250bc88a42118caa2ec406e80bd186e1dd410887db988e0ce43e9c185187d084632a8bb109fa051c01182110f03426c9b04211810603b41088c4f0a0631423bac655176203a461d80bd02d230da32ac0bd213a1954058835e8cab13f407b80bb017a30dc392874b028a15b40a3857718a2497c2fb440b817a30dc0118774828f02f461b80f70056051c23f84790ada195462784af1762427420580bb0162051475685e6881700ac0a384790caa313c2578bb10956312401c80bd213a120423f856d186e03dc2058c5103960514715872b00f1102e32a8c4f028e037405e8c370046102c62187759f8a03cc6238ef9067230fa205c02b028e11e432a8c4f095e2ec462980bd186e50bc20581bd039230ec623834527ee315232ac02b028e11e405e8c372172008c32a8bb1213a1dd405d81bd039230ec6238ddb0f02310a291c03901b22eb42918c4d09a643da3c0cbb101b21204793872d0e5e1e3c3ee881905a51dd6015814708fe02f432a8bb1213a036423c84810ada30dc07b8751a86a051232ac02b028e11fc2b680bd186e42e4074942d1876314c49d8c54881700ac0a38479090211fc2b680bd186e42e407b840b028a1f2c71580030ca9102e05e909c847b42e46f68c41011a23820a3c0bd186e42e407b84fd0a3a146428a8c51189a313c0e5808f01b2051c3e5823b881630da0a3c0bd186e14742bb8c5081bb02f461b90b901ee037427e851d0a3214546288c4d189e072c04780d90aee3bd206ec0bd186e) (ReplayFast.packedGroup 6 0x57403c824681b3005406ace5b18a902e605c8079839630da00ac015188501b624793f8802b005462940679ef630ea012c4a50515005629393d901d22ec4012806700d201ac00a8c3f18961254622825b187a00dc03b872501aa3152012cc5501d22ec40bc8025187e190c0368f450196310410882c31daa311c3bc8eb50f661fe4392811101d212a45d8402582f231540748bb100463be40128c4b092a03646278513189a105c08687d10e5e09241278c3d006e061403c801502be3b9a06cc0d9030a2c92012c4fd0582008c4128471189e0aac0188e2504960092155c0e917620b044128c4f094e0364145d3f9273e1cba0bcc1790a4d06160748bb1092a00dc27e8023194a01dc62687250a361f1c6288463284e50149ff417998aa03a45d882bb00da3d140658c4104220b0c76a8c470ef23ad43d987f90e4a0614625850f02f106160748bb127da03a45d881119e4e057c088909c80db0aec0748bb1019213f403681791896209428e8519189e314462684a71e86395c0e381cd03de30e46238c41073a42ac0f58c3c82f31254389406d81d22ec4036801481d34fd47e88c5500ca05e462780ed030a14540658c3d0fa6314c155942f01d230ec31781eb04723e4477d828b0f16310441f82c7188d08f611e81a2830b31546258179189e314c7e88c3d0826380c258818506f905e63e98c5301d230ec01182bf186e0b7462583570f221f7425193f11b9e31442c4815d02f2055a1abc0e91876008c41f8c47188a05f477f42dd855e1404246863127e21f6476d8efb1f710afe157942f18a603a461d81bd057e312c280848d15650afe15f80e9187606f4629942f09464ff415780611c190afe0748c3b037a0abc030942f18a6023c05b800f189a108428c84a302d24fc43ec92d71df615b47bf8238856f310ca1782b703e207e461e8f2318810ade28c8c4d0a3a314462a942f0046093415b9425048f129c12342b7839607341ad424780ba023c15984fd0e7223848508031083238920a5d421094a1474034805d1886091c23f8589186e42743ae8ef7056e052c06542b781b20b241628c47188231540e4808d1629091e20c8c490072108462684a5175908f61c783ca83f707eca0d8335188650bc01193e7188e08f4622834f06a20d1c61b94071972430211ec1fb28360cd4a178023071e0c2c1e587b10f6a3bdc766940706c230da0fdc1672809052e0fd8023188631140a4815f1eba42720a4c251187a1cb43c787250efe008c11e8c47029230dc1a78817029606fc61d41498e4a1dfc11e8c4704a230f4396878f0e96030c5c481c902960cd41a88347029215b42bc93e882970334060814b049a37b427f8c41068a0b5461d423d8182094461e80cd069609346f681e904e231020fdd3dd03bf00dc066807682c707ec1ac824c81ab3ad43e38163002e423a058c2af285e008c77b8efb1e4e1a4c0af8feb213902bea178524815b30dc0e48f3e80db035461d817b285e310c036821101aa30ec7e7823d25310056a178c4301b2313c0368211104a312c61b8579213a30dca178c4301b2313c0368211104a312c24a80b1015a02bc0ef8c511eaa01a461f8631002a1f3c22f41dfa13a30dca178c4301b2313c0368211104a312c24a80b1048e077ca1380690c6230fa123c4950f9a1f44715872f0076001403c423da85e310c06a8407187508465d8942f188602c401182c1057e315461f8c410c5e3b543be87d10422312c24a8de309ea15b40af8157213908465d8942f18860b0461f8c550c5e0afc6208ed50ef21fe43d982c3188e035461d821102f6044601181571dce15b42c4833518a21bcc79a8839079a0e3c2d88110842330dc84e942f18860b0461f82c3188e0ce462a862f057e310476a8eb50e4a1de471580d9189e02b45e881430ada001403c84810942236c62441df819a0364627942f1886315441280cb1896144c08684171899052e02e8ded1096310461e808d056e00dc7514147a16230e2088c1a91871043624a908e81bf30fc84c8bb10956312401c8c530902315431780df0182043462182bf05ba310476a8eb50e4a24fc03c8fe7187504366298c3f0c5e2ec4a1790050e5a1e3c407935f05a5037e2558c490072314c240851500d614840658825019a0d14621807718761c9439687c50f1e204441f8c4681bb144462a40bda28e30fa011c0dd1896503462a80df02223144011814718863d5462780dd1896084461f863703be0d5c05e8c372172091c0de8c3b01d204320a3c0dd1896084461f86370222314406f81df06ae02f461b90b90046091c0de8c3b01d2401c5d888c9189d037e1ab8211187e037462580bd186e42e40a3814b18aa18dc71c8c4705860b1c6218c4101be3b54627877d0fa242f48258c4d1c0231220a5c0c906ae084461f811118a2037462580bd186e03dc05680d9285e313c621840b057e052c62a8c410ea618dca1d414798aa051c61c811118a2171c62685b106ae084461f80dd189618dc85f42118222314410882c51882023485c82c1188650bc05e8c3700be0b2462381c90e861f541af8edf0e9e032407b823d18763dac3e58823268e09645d8435f828e30e406e8c4b0b62171c41d8c4c847b02f461b80dd189615e40748bb104220b04621942f017a30dc1648c4703920b14620808d21720d7a108cc550422)) (q (ReplayFast.packedGroup 6 0xe4033407980ea311c0048c37002a02fc011808d011e000c0078c41189a01e461e81f3120e312403387251d6a056c9ae8c3e80cf005406680e91762008c0888073068a019a03cc015188e01d403c8c3b01e246ea03cc0e91762002461b81c9002a0334011816707de3c94395876d283901d66238079187e02b403a8c490046023462081f9011e313400a80bf120e30f40068335001230dc0e480cd01d22ec484e80b080ef03a45d88015019a129403b40b182863ab47924075815a00340018335001230dc0e48015019a03a45d880b1188603cc0778c4f1876126c0b390c100e902c6056808b1872003419a8009186e072400a80e91762008c05883451876059c0a187530f6a08f2058c2cb066a002461b8015019a03a429080f501621d2c0a1815f01ba1cb43c78f6905ad03760748111176102c60748bb10e4a0442056c335001230dc0e48015019a03a45d8805d0ffe3b7c392874f015e02b40888c48815f002461b8015019a03a45d8805d0046313c1a280f31876310c75c8ec1067630e2056c009186e07240748bb1002a033405f8023171231141a3835100f630f401b84a511c101ee0f8909680f3002461b8c470392005406680e91762451c012c23b001300540748bb1001203bc61d8173015a30fc84c80ad187e009475a807b066a3d1c6208015001202bc03c86d1016203bc61d80cd01d22ec402e8fdf046e30f4007825b0ffe32dc0dd91c88163005400480f3189e01e428085032822312a057c0ad187e009475a807b066a3d1c6208015001203340748bb1215630f484c8fde815b4fac03dc0090a4e008c77380250fe6005400480ef187603cc62780790ada033406080e9176202b46258589032231440e08f590de20e1412d83e900f630f462383c307823f7a056c0250f8e005400480f3189e01e42b680e91762123c280940308c500963928015001203bc61d80f3189e03340748bb1002f12949ef400980f200540748bb118860024625858918a2005c3eb8c52802f03a45d884c100f20024625858918a203a45d88c43004a30fc00a80cd01621dac3ec80171bd6313a00bc7f300f20024625858918a2310c0748bb10ada005406680f1187605cc0e081db188a0fb41f78c47069a4a2c37880dd0bc900266218025187e0abc03c856d00121c943e38eb5211a500c11c801708c100260748bb1002a033401180091dce057c8008f26801303a45d88c43004a30fc03c856d002a033405f802317120cd4368800918a2160c24981df00ee3c9c61e803902aa388c84b8c4880130abc0748bb1002a143405681c118760d14245806d0d260024755877c815b00540668382804b008c01293eb1dcd00966218079002a033406080bf01d22ec40118b8902a202b462585850b1a162474d8c51049a18a42398c55005e314c28882b300621f5c3e28673004a1bc43798345188e3e2c0c840ad82be005406680e9176202b439284931e4d02b603c815f188615b400a80cd01d22ec43e38c4511b2094461e8f25029218a4a06846280f3008c0ae940900f2312ca0180ad18860abc0748bb100f2312c011815d02ae08b400a80cd20021c4a056c02302ba02b420a8c46815b01e4625802302ba055c1168335015a30fca018015019a03a45d882b901de30ec0df80f3189e123c1c840ad80464fac0ae4079804605740ab822d02be0cd400a80cd018603a45d88b8900f2313c1a280f318760644621834f069a0d4c1a48c3f188e492c15781bf0c521ff203cc02302ba055c1168335002a033406180e917622e242528079188603bc61d819104aa0d341a98349187e311c92582b9037e18a41c8407981d214840118157002a0b2c0bd80f4802b02b4627810d00f230fc00a80e91762129405887d9015d044601c849b27f103560de8c3a815b314c08880ad189a023c62a80d518961454086801500f230fc15780e9176250bc02e862f27ee311c0bc8741202a3b141e08787285505e662385150392073461b8c511f66162486b85f68223315406a8c4b0a2a043400a8079187e0abc0748bb1285e120405884bf18a61e2c40a862f27ee50ac33983c5188d02b662a810d01aa312c00a8079187e0abc0748bb1285e04446238179267641c42408c53015a2e642c481cd18a105e603c80d51896005462a8111188e30fc15780e9176250bc011862902f211b4056815d030b1b3c66f417980f20354625801518aa0444623810d187e0abc0748bb1285e38842b68e39186e162462881cd18a612a45cc41558046057c77383491889044606a8c4b0a2a0554086c0d5189601ac00a8079187e0abc0748bb1285e13f408680ad213a311c84d8c4127fa313c0888c551c0e312401c80730e4a314c75a862f1da9044606a8c4b00d613f400a8079187e0abca1780e9176204340568781188d043606a8c4b004604440868156822303546258023045a0574086c58901ba314206cc3350046057c09f82d081ab31540748bb1002a01e461f82af285e067a05cc5bf034901e603c82c518820054a17850480f301a403c8c4f1d92313406a80b91895035603c8c4f00d23d5a05cc079189e01a405c8f5318a102e66298507002a50bc0748bb118aa18b41598eaf0172311203cc069002a0b2c62980cb00f20adc06a8c4a80f303a45d88c53002a50bc01180d91896147428c847518aa314462682490486) (ReplayFast.packedGroup 6 0xa1410142c985920932203c19503a60eec748902726990ff61f28d5487f706549a643cd8606490a1e5ce6b067d0f163f0929310410f0e01c869b22390e463e192ce870723c442088450f2a1eac3e18f0d259e1d6c975437d9ede197a0ecc1bd03b10d7e0b7934486b71a74187830d24750d6608c811d13190d5e38693bc86ab151c264900f0ad10d4e21e86268693439486f815321450d1e74788410f561fb474a434580d64b2209bc055026e114a19dc01f005204ca16ec029005a48bc81c845285af0eec1e48ae480db01b4280912485ab090474942d1820e45f215fc379048a0f5495942b982a21b446fd9248856f0ecc0f342ab9fde3d8a153c04d1b5d0a4e071828b809a0282138cfe508f508762aa85530439091e35492c30d4108f63648e9c8477298c538423796122de2116c4c90cb9084613f83af054d07ee110917a83f3400c9b08597222d07ae38482df0cf507a699491e1205e10cc91641dfa36e39a48bc41db888e1cca0dfc30306e204a4197419f86060dc4824417b8a8a414c9b985630256049423992c111d505e60bc86af16ce435c3578b670d662a549028b650d662a540bc83e10d622d5c00d86ab0cca198c5018b350e124e447a08e590e7d05e63568b6a82b70c0c1b88e9282ab0ed410f8fdc829700ac01081308237046c08e896c828f1d140a385ab168d05269c58b4e828f1d145ae414392b249644a54111a08a4d5432c410d97964f5a07ac545231103a62ea80dc81bf0a4c3c2831a81bb1aa499240d988764d8a06ad0770acd02fe1bf932e817b1a5481d40bb8a7a410a057c663157902b63318ace80f7133c32c4079868215dc73840778cc62a0203ac66316e501ce3328a0880df09fc32f4067805e183c142803880bb04bc8ea80228073132432f40318dca13cc77084f8804b461400a92de802f088c8a9401582060692004c92312660f041e4892c800b001461f94210012310a002d099000900267538005802a005c00293fd0689001600b80e90062005407a8025189a30eca068c4b001230dc5d88039187e0014392874b1d6a037c71090710ada18a47638822804b142c62a4005987600e461f8009186e03a45d881670062005407a8025002e503462580cd00e6019c2f380051892381c46d86290ada4cc4715882280734f740048c3701d22ec40b380311886009400a80cd01823c94392872d0efe1e3c02e8c4105aa00e4623405d8e5a1e3c39287c50062310c0128015019a37b43148c55285620fc1f68c4725161bc43364031802e505c00a4025802e0cd40128c3f0176002461b8015019a03a45d8909d0ef5009600a80e917624ff4627834501e607ec61d4023860a3cb200bc025001230dc01880d5006202bc396878f0e4a1f1c0048c37038630e40378075187e01dc00b8c43004601741aa835d00f2312c03d8c3d015a42c462040ad802a0334a0c407b802a0d140048c37017e008c5c4807b11a2312203cc015068a002461b81cb18a2070c61c80e917622e240a58ff521e1017600a8031015e1c943bf8009186e070c61c806f00ea30fc03b80171886033406080e91762008c8588c4127ba00e60f68270806301bc03a8c3f00ee005c6218009186e005406680e9176201747518031000a00e401b8ec3189230f419a80ac80ef008c046808b028e310203ac06f001230dc00a80cd018203a45d8802300f230f40f580dd0e4a1dfc75a8237066a311405e8075188609c4620807707fa30ec70f808b028d01de0748bb100f230f40f58015019a030403780dd0e4a3ad411b8335017a1dfc03a8c4304e2310411c8009186e01dc84490c7038630e205ec009186e01e461e81eb01ba1c9475a8237188a01bc00a80cd01d22ec402e816701b230ec3ff83fd0179037603c8c3d01d22ec401b8009002a033484e807280f300240748bb1213a01e205ec08d0116003c6208c39081208da03cc015019a01d462180bd07da1ca400a80cd01d22ec403980af000601e205ec075188601bc0048c37002a03a45d8807700f206f461d8345015e1c943978eb50fba02f462588c918a902f600a8009186e06f461d8345039631440e18c39018602fc0748bb100462e247fa80bd01ba148c62440dd80ae106401781e91c4608e42c386291f0902f600a8009186e06f461d834501d212945d840af802a002461b81bd18760d1406680e91f3e2ec203cc0751886002461b8015019a030c0748bb100ba1ffc76f8ea3156a1c9477d80070ada3c9c11c848108b618a423e8c4a80ef002461b8015019a03a45d8808d011602cc6208c3908121dea03ac06f001230dc00a80cd01d22ec40778c3b037a1dec622833507f6005c046808b27c5005e0048c37002a03bc61d81bd01e6313c06680e9176201743ff8725002d01be0048c37002a03340748bb1188e07240378c4301de30ec0b380bd284601be00a80cd01d22ec402e8009186e311c0e480791dbe3bec3a787ff0e4a01d40618067189201dc61f8339228e3b14349815b015e18a4037801300da3fec625856d1f0901de03a8009186e311c0e480e91762017400a80cd00f21ffc3928067189201dc0188037187a02b60f88015018202fc0748bb100460934314802f25b610646268c4b1d5e314a03bc075001230dc62381c901d22ec402e8015019a01e43ff872500463a8c7bd8c3b00ee0d12033c0e91762))) (q (q (ReplayFast.packedGroup 6 0x4c74080931889bf0ebc18e8e8d0f321a0c35986af10061874532871515a1048614d854502761bb42b1860102410a6e1d7813b0f6e1b9c2d78acf0e622af426f90231fa60a6c96c45af875e1b9c33190091579137e3319045159d101e20c92d083db151482993730e4a10642b141e194be2aea0b6c3b5075e288420381ed02760ed436a8043075e1bb41448a4d032a05b4521853b03c216bc3af87df036e157c048922109be28ec29684fa8b5f0a2437683af076a04ec02183b303da101c515816d03c22934521853b032a1fac778901d0b6e1f1c25e85db142e16bc4168761036e024426d84f9147516be90f903f22b6154400d846d14a246840f48a4e83c32934521853b032a057c36a842b0abe1f7c3f287eb0ece40742db81b7097a136c2ed8091147613dc0f085af035248842d38fab09622eea2d7c551029e38220f0c1390aa20404704416d83da04ec1da8a4d032a0ecc515801b080e057c021856d0dda1bac14485590a8a414c0928563025607843ad81d50efe1e843de882d07e21e143fe8a170d660bf419f86d9055e05b42d782d30f1e1fa23c2c01b205e239c52791a114a11dfe3d587ed269a0e5450b868b201640fa3adce751d21078600d83b90776285c09585450da24dcc3fe84190d3a07843924407876a24841da83af144207b409d83b50766010c3738a2b149a074c20381951d22285c3af87650da21fac77887c107e64b3c1dc8a550e02176c2db85b90d1612f41cc826f0cb907b61da896c82db19443278a4f002e2942021c1ed076a05b436a9221076a05b40f680431486046c49040438f9a0ed40b68043142d0d66960802f0c1e37f20b6c1150dda414c1d9816d0086045436a83590eb629bc49a931f255d1d6e1d9816d076a28ba0b6c75b022a010c0b686ed20a6047c08c894b263e2a1a3b7c3bd10311d6e08a86ed20a605b4021897513464c7c7fe474d8dd6477487185ff257509ce328864f135e005c4d8416d8dda04543a6905304e6010c36a813b25e205449cb85a71692268c0ca876f0eb605b23b7c6ed022a414c13986d507720ef411e92ac8eb7073c1bc818a82db05b41f9474d822a1b54376905315611d1e4c1811912611c5610293b284e71bb41d783b50086045482987f90f6e1c5450f931f0f09010e1da83af008609cc38ac983023e2882139c6ed075e010c08a90531585010e1d98043022a0ed43769053145e2bba0f6c6ed26fd04868c98e010cb1010e1dd82fd0d6604542b683b50dda0a2482985270f5637bc9a6827305fa1acc1dd85270f564d347368def0daa05bc0d5891300860d043d187bf07e2036c15682d31f121e32021c1ab02de073c07d808d0f2a045402f813d26661d6c0c4874d0e8e1dbc0428043244246dc02081ed04261c5409086150a860f12293c3bb05fa1acc3d087bd067e0d041f9877f07e109ce1f990c90f7e059429387a30e9a0cfc77182b503de09ca07ec6b307760bf4865831d0f261e543cf8ef10f7a48949a683f307e20abc73680fd02d2036c76b8144904705a45dc481987e63c54789481784f219723fed2b91bfa04c43fe92c0902309bc9b0480fa5a245423fec41926e511860ca811f08c10d1e0ca83468fb74b043ed47f9942625bc08f8a608fe728944c4811f158d1f763e289788fb30854110802e8f8b1f143ec89948fb71b4475b8ee88fb30f244b847d7909a19620dac1b50ec61d7c72687eb1cf11f560ca81191c9e06d23e9c5db21851f3e50e8f0514291f3608a931e83c33a6c0f047c9a25e3c5c39747c787764d323e2c3bd077625da3dac69d061e48ea3d9cd211a123464661881d17b11ec6376873c88c3393c230479188563fca3c2c78512fa04744884785823e04644974783823e260a1c1c3bb05fa0e0c6d8473d8a9a17ac39e8c248f030b2c33d477fa666036c1578ed68efb183c3bdc27d0cb51de6832854d0da24dcc2ca81010b051dd6829876d80361c923aecded0e690a7e14f912e8ea706ac967474b9c0e45423a2c9e514d104ee09d85e900363d0497647418dce1b6a09dc6ed02760ebc7fb8e1b0dce196c14b867a8e7b1b247fb85928e5f0ef4062406b80d61cbc90547398346173a397c69d0d3e13f4396ce210cb11ca635986ad15251c96092812b005d1c6635391da874b0ebc1d242718d2209c215bc711056d1c4e2eb926c8dbf05d471f46938c0e4de20fbc1f7269519d6067935080d301a446046738d924e42336c08918bd13b607384ec8cc30c3c9634655861a47da2f3c70d237d03e636f80f88bcb388446d84f68ba324ac13545bf81c640322c4c5c72301161e0298e768b0704c409a805523bd149e0e1935a8a4b12bc290452386c23f92290c18315ed100e028841b09d2114205cc10301710fe61fc84030ddd14668958dac84e31a5434e82708a1b106475d44f5877613d2285c7a70d2e39ea283c7a3067d14162f691088a0714cc27fc4bb1f0a12e227ec12b0882159a27ac2fd1cb9130688f86f8897f10c42b1447d8d9a11b48bf44718d5e1b62232c195077a0d1a1d0c44521c50b261648ded0741118608f81b486e30dc479981291d05117e579811f13290f4e06585ed07a61b947c643d38b9a17247f686970d360f4c8b787052112198222ec10b062910ce91e8b131296168c5a34417811a3bf220ad3b51fc9104e2ca8101251d102e0a083428813) (ReplayFast.packedGroup 6 0x27fc2ce89fa88eb1b8c33d41ad88ea06bc0d68ca888eb00140d58c7282bb26b44d485dd1369042e371867880d71c54526406584b201ac2c28249009612b403585851eea01940ae810b269e43c2032c4ad00d6161420c804b04a6019423a84771eda1dca2c2c4ad00963dd420c928708f216342c280c90186021c0a88e9b049901ae256841904ae4b2c2e284ad0ece095c0258f750832094c032863d0f0a11dc06480c30a3a11d41218df321e237cc392806b031615943bf877703c911de20c87850c7a3dd423b85450ee6049474d802e8b8b12b40258f750832094c04380c31c5e11e423b863b048617143b9c78522821dca3c6c03505511e168a984528eff0f8c8b983ea8ee7454c2284767895a1064124825725951d96044808f18cd170e2e1851b25a9143e0ca8e6e88c7143c231475f8da216548a8869f028d1ca635887288eb737cc2b44147a2aa4b120a1c14702851d662bc85771b2d034e66c8cf707de33aa068c0d1199e034c62b40d181b6034462c47518e4a159a0e4c1c906e1154e35084278aaa154c01741c9884e1d620e2c16b0ea106ee0dd81c3037a072468641bb8eb606ec0e28cd28eb7331465f474d875e09fc152474b876a43623a4c1a507511d060d0855502251cc670d9290819f033c69a47198fba1f144c4471594aa17745244701a3de2dca375c60d0c1e1c9236bc6a71f911a0e4078e1a8bf7169c4f445c580ca011c9c145b787ca482c839455fa41e2c8226fc7090cf5136e2e28fef124a1592230c4f70e9213ca15cc2b91682199c50642b98cca27da14dc6650cc627d2139c6e7277906a69bd85f0827709f430792fc807f462434d904c806b00d43a089b3006a04ec3a08461035200fc1d78ad30dda1b9c15c8b5105360454139429b96d206542038f0d15361e6c3b28e9103a60a6c4ac42b996d206543738559023e4c9c203879315361fac77886d105710a6e2a280430536158a1e5c3cb07e5118601a83b30dce1b6c57f43c7832a05b20d4c74103510ab65148969032a28720d4c035076a294a01fc035076a1d0452983b3006a1d0457f80350e820ebc01f8ad28243181c38c403f878e0ab401a813b0e8200fc1d9801b16d206542038a9b024206a2203ce651cce1f1a1e3c2ad006a04ec3a0803f0d9a0ebc56986e71e1a1e4c3f58ef1057206545b442b9818a1cbc1dc8b7916d2488c91942ad806a1d0401f86ed022a047c139d05316a106a678681950f261e6c77887650e5e3a4492f919a82db0eec3d487c682431bb437585450caa07b201fc6e7006a1b3472989b2806b0ecc01a803f131d010e2a28272807f00d401f812102da010c09d83b5075e0ecc57c81950352193c3288afd002e2bea0d4c01b09020be436a86ed0dd61b9c15681a9255e16b449b817b14e61acc74641a98b5a1b5449b86c909024abc2a290530ac604940d482b90b2a3f5c36f8d2f09262f6a15cc6c90832497423c42ada2d62c02139c56326e6101c9b7403582da048417c804302761b9c78687930fd63bc4139803522d63a3434286ab0d5e0f1a01ac13b008605b4090803f04e63c343c98ef119fa1e543de8df7006a0a242b680fd0dda193c32885a70b5a1b5c230925f05720a7c841872f077a3c6c37b81c103aa06547d482ad0a2223d4767446196de2d3c54c895723ba07b215cca9d12b60ae45bb43c782f206541ca85b70772176c38084df16ed09ce01f82730b4e268a139c16d0086048401f8035051215b407e82f90dda1bac139897522d63a344da86af0b5a26c40bd891285374dcc2558678839b021484a403f82da048417c804302760ecc37682890536136c56f8af9131e22fc9df819515de14ec2fd8a731e1a11843c9879b0fd63bc43b287e3203a16dc1ca81b70abe14240e683c701a200fa2fdc3b302762be437693bf15de14ec090801b02da010c3a68afd0d5e0be478687930e3617ec7f444db8536006c0b68121008604ec2b686ed0512136c341819516364efc5a485ab01fa254c54a81510e9a3fa47f9874b1d611a0e0b6804302423c343cd87e3053604ec3768997135a4efc4d1853b0f22157a26dc16d0086048478687931de21fac14d82f90dda1b9c1ca87c70e5e0ee434184db132e25d44da93bf0da21c044d185db1ce51a0e0b6804302423c343c98ef105f20e541dc87c70536006c09d86ed16362a549df8b490b5647744a987b50b5f05441bc905c89b705b402181211e1a1e4c77882f9072a0ee4397901f0f361d943f5829b0dda1b9c0db8683277e16bc26d901d0b721f4c5a9468384de2c8c36487010bb616e425e8fb08b5f05b402181211e1a1e4c77882f9072a0ee439787eb0dda1b9c9df907d16562cfc29d86c924650a6e0b6812105f2010c09d83b30dce0a6c57d89af163a2d940ca8f0d0f261e6c3f58ef10eca0e543e3872f036e0ee454b8b730da21c042ed85b70b7214ec26d8b4d1f822ce214dc66302da048402186e71e1a1e7441a91a105362cec8048b1e853705b402181211e1a1e4c778866302761b9c14d84df032a2c6c8df8b3489bf204480f429b932e46fc4ce4121875e0a6c55b81210c9e19445688017159d0a6e14d83af0dda4efc2d78ace82430ebc2408121159e198c26f8abc812f025c765877289bf0a6c2a2801b075e05b402183b50dda1bac82985630856111c21a84df21a21b443fe83590c0e)) (q (ReplayFast.packedGroup 6 0x18fe4bf85dd1301182632186410a3a18222c0c69b0b0218fa5e5d3690ac92f26372867a977749bc5af4b1185f2081478549958a8e2c420c2c2490309148e2a28379010a4dcc9d884fd212a11ac233802f115e2654120826a82c709141208163005e10c429184b69773185c78444c18da200a40a9834906ce176c1dc84c107e529f61bc8085125e06fc53e802f024643725d8c127005d2eb6218876c964f0c3c9894b118d4e47547be4a7d810a06fc497814d005d198633092cc94db0924918492f8482085c13441bf844a06fa489c9ed028d24461d7933891a3153c55a4819898e00c23fbc3d1143d184e1598ee48bc714ec8628f0c82db2c8402dc05b02da2c7438886630cca2c2c4f483b30dad05b60b68a7b00b61c444cb8911163a485458982fd07921acc2f18b1b0c261e84416884106820cfc8d08e71027a08c458f85db1c364e1485292168c271e543328913125d178e29d81951e0a1eb441788d10c263c4a0b6c05b168e2c9c0b68bac868f19944f8416d8d4e1c443318665162227c42eb8e3280b72d1c02d85e314f61fdc55b8adf0d662c744cb816d03a624f440c85db068e1be458d884120ca1e5408a812d26ad206617e86b310323c143d687af0f561e8c4228a6d00f22c6240cc193032a1c3c58d47f7968e2c8a2f1cb4700b629ec5d687b7242a4abc58e89970cc62c2c2f187af0f56211453e45e38e4e4d341378193032a0f0c58d416d85fa1acc1f98819194e49f4864816d07961ef432585110aee38c40ca87ab0bc61c9c3fb8efb1da92eb65a392ac954f09bc8964a7da09e29b617e86b30f4220b49a08341234208c409e8a5f8e622c7a293c1410bba23c216bc3c9032a185c77941e18f56149a02dc1e105ae29b201bc03700b50b5e0f082d7154d07860f083bb14be29f21fcce9d07b21c2435385d705e60fe439f4af39b4a2bcc86b47eb858e1faa3fcc23d1d3a3a9434c86950ff20e8a179c2f31cb12e6611e8ea51c3242da49fc5890d9224fa0d4c1a91b4924fe384893e97130b2c26f4b47963a22fc5a0c66513d1219674e86fd10ca1faa206c38508192c9629e9394962b151455a4b0992d215922c1d36b0b052bce90383e2915f03040f24703915e1c0a572c5ef019513765e484dd02d6333226ecbc917d1135657284dd09ae135463f44dd9b4e13746404ae5990636cc26c8da8957f09a455f826495b709a4132804b157f03ac0434abb86760cc22c2c6730b091d6e07280a48037006c3ad475f80361d7a2a9c01b0aa5109e00d84268b8b006c2e241478036051a0e4c01b03911d4600d87508dd7006c37541ed803607b21acc01b06b1161e00d85868fb3006c3ec47db80361f6a2dbc01b0b6d0dc600d83709573006c7a7437d80360df20bdc01b02f50d6e00d835a843b006c10e42dd80360b72168c01b05a1239e00d88e6956b006c93a434980360d22123c01b048d161600d85849567006c76449078036241a549c01b1dd11cfe00d873e94f3006c9d74a71803629e2537c01b275929a600d902e945f006c89f4a2980364d6250fc01b2431287600d8f3283d3006c0f44a1580364b6a509c01b25d10f3600d83cc87a3006c1e849f780364b0a4f6c01b258127ae00d926693cb006c90549d7803648424ddc01b2315267600d8f44932b006c856498d8036426a4bec01b1e8125e600d901292ef006c803497180363f124b7c01b1ea90b8600d82e08197006c065402f803600ba4b4c01b1be524fe13f893e8b131c24812827f0d3a1a5432e8e370b121bf249fc7eb0df924ee3069196926b0c141bf907e8ffb209481243d380361c24264822d0ffa24cc13c8f411cb20f4a499c4c9045a44cc1008695058e3a72497c66316151ff600d80c901861ff2496c7091d4a1bf434b86950d96172c844865a9257199c4f5492383a60464894491392264c9c4cb491393d203a451949118f6e2ae247ac665137523b634c869d060e3a74725865a9183006c17588e11d2e38d4298852909c64c84460865891d7199458e48e180361c24347869105ce3a7432d8cd50cfe0b1c79b40dd8e12037446dc7091192138c33c46498c0e192246cc82d23411a4e124869290cb0b1c10088651e551fae32e87eb0cb5225626f88950cf1234617e86b31025232600d87090cf2137c7c686591f8a230634a8e9c917f0b9c26f489580361b2c8818fc50df921e69db85972005219634b85c30df921366ec8dd30b6634e21cdc01b0c02132432f828507364c2c213439b80361324300865f050a44741ce87670736112421b93ac80cf111c0334767803613247248767050619721ced11d09920e7432e483f84fe47b4037483b889643bc2b4483986fe38a2033c01b08a244740d08066906f1a84412c01b1edd2046091880f80364a0a3fec4cd07a51fe62c486588fd7183467847e9825a41923f2c435004d02c606b80b08497092c94240cf8576033a3efc5d320c51f765f5816b199d1f4e2d884d08f9b023c0458cc88f8b0bdc35c83c122f221044218f3d0f2a1e8c78783408f831a7c19647b5a2661a6c82047a9850a0e9a3c8c5471be91e3e3a582b88f0b2dc43318b3c8eff2afc33389d68eef02b455e477385fa0be450b47678a523cda392c4450bae305a38ac43f1ca61b9483c463d8e1a419a31dc30f0b5d171636493370e1219e433d8f550df91616990823c88ef) (q (ReplayFast.packedGroup 6 0x40d47768e63269e0d148784dcf88da1b342a2841320b136ce1bf90569b5f1b1c2a9480f943a00a44074ccd8a8a3334366846d0dda3324209832c90230dfc1d6881125bd36b617e83989b5316745244da7832204040c746458d2e19144b44d9792e21bf269cc43f0c4d34be1578f5e9a43190c3209353251912fe2b284bf0ed9271632589c49a3312bc9004c67813207ea53ac2e7076a29dc6f6821f18cd27164e28a749a1b0e342e84a918d5e2a42684c9270b562a1a675d10f16cd1f3e0538cea829305243258aa2855b0ab43e74abb86fe2aea675ca990c962a5a0b1c52d1f82175c21d81631ec11d06189874095472a8c4aa4ccf888210c44fb4ccd8d9a11b42a2841320a5332634f8309251d33161dd8ad49577021409681e503211fde1838aba87570eac3fb4cc397d619f2132c3b514ee087c1738ded0552099c132837f22192a4635886b3152132fe0a788949973038c1524cb7889610e40174ca9987a4192652c491181d0a7614e8966962b1a9c58a4c8581ce46ba641c5450bae1f943ba4aa58b5a2a92640c667150131466288a0498ff138433e499f933e0a82639c1c11dc9239e4738640814f04e40534c67a34e099a62dcab925e53166136834b04cd31562a889fc988f0f849a1418b8872062a60bc5eb1ff12c3630090231fa6244c8f089070cb11d7e10c802e87ff4784114802e87ef0fdc1ff418b8bfe112c53840a7961a062c05381e9003a47844b4843f182e0534705875f0acd305e586818b014e0d6c0f4802b240610fc00e91e112d240ec34a8c171fc2174c9244b2d810a0de41364b0d961a1b545968142982f189c3ab825f0c42189c3ab8695261d2cb60c580a703d2244e015801d23c21a943008912961b062c053808506f22c34173822304d92c36053818b14fb0d6c0f4801d0d4a4784300814720fa11dc3338b2b141f1674597492ba4e62d4a20eca21077a28aa1b5c41d15f9001e169800706d61e2a380c43f1255062e380818b014e478436a8ab1241e4c1c9828969005e27f6368931a883b26c40e989568317029c8f0837920b6107498393050eda00bc0a6818b031a02040f247259616199c4f4441d814e1b543808725083a48540a8903f25ee225496884190c411d7e080813100a61d7a4cfd1af0549259e276867c92574c1c310869b0c0a1d423afc6270c46112c53447258e4a1d7c9074779888a41dc8c4475f8e02029c8f0930b0ebe054c0178a69086e1882392c6d5014e1de490a9307088a1c9431086050ed91de6053870102a21d7e35288950c4210dc22491e10ef21d7a44ac6030d051de68388e07259619e417882e70dca11823a4c5310a52032a380d205014d1b7e06181e48bd324ac5864523941e199c5a14465933e199c4b340a5a4b602921edc9fd0cce2cb21a4c9e10cce2baa0dac6511ffd068e29685d71ec210ec8048163a67647fc27d40a7814e04e63848894814f1194623864f163a416c57d81390d5e06140b1895503c649dc4d7895503a615147e08b390346293c1b78155140a024c6368c77014d068e2a289af12aa074c5b986a7062e04648418acf034606d4829906520b21b9422083490bea145c33c434986161b44872834902a60d340ff8748836b0c2c4aa89af02320c5c7e08b390a8a0f6c2ed852316ca06d40c990470721148e3bc91df0bd2381c260cab90cf90f6e36890e50b1e0d3c7ec86df08d60a7e55c826683470c2c2a28c5919460f6c5f58c17098204c20b1d05b08ca2bec4d78c470c9e2c7409c86a7030a0de42918a7d010a4e1c6258a4f1672068c185829f0e0209045d685f318aa316c0c6814d02c62fac62fc4412069316e59c80150526411c64280931409315604283790d4e063c0c8814d0256058a5d6d065175a477a380c26b05ce0e463338a04853f176c3808b650a8e174c83291df0b9210c499d8c54834726bc5b98acf077a068c74787c9053e21140d583908347176c38081a316c931662a291f10da20c2c82e836502a609145f58c171049315e173884698ab2fac879413988ca04e4629cb590b3a2d32628c6671671312692284608273311c327846520b604e458e8b4d189216ac4aa4c4d904a051a09ccc470c9e119482d8aa3163a25541bc8085270e04e2623c465030a2dba232c465188e192c0c28c4d12ad313e99d84b4989b05242d28b5b1f824e22053cc17014d11960c2905b188e1194624864b16b616745a786631676312e296843b206931261858379010a4e1c36881510a464c7c91f904904822fac731903508ce015422a82d1073a4922232c64b030a2ddc82d8c4706f202149c381390c96061457e8b5b0b3a2d3c53e8a5115a226c46248465053e475c5b34c498bb617740d18b6694fb04b453e84312215068e832870f0ba64dac0d14139810a0de4291931f212a0f9c0cf863b262225dc09c9034988f061458fc64b0ca22c7a1e7c3ab079e49aa622c44100fe12d2621c70116c93106100865c987f4e645274c3d8a8e174c61dc7390206173a5eccbd906d130e606185f4986f0f845f54c258d4e151c3504c178882305c25d4a718d4e25a45384c17808e159a5f5c52b0a66032a5f4c04d05512f6e1ed80ca97b30c0c1a6815702020cb24ddcbcb13750dc61d68370976304bc5d84bd18bae26042b28563086a1db24c0c5d70a9225a43b684470ad525fe08c81d31945) (ReplayFast.packedGroup 6 0x1fc05f88391cc224d43e0c7c10bd11fde1e092ae8f830f6c2d382b887b70f6c331866513e517a64f385e88ba3125c2428ddc86674e9c15040bf866601fc3e080bf0ba22ffc80182648f830ccc10f8ec48f4f183432c46dd95162aac1de83c114c1174611290b4896b09b47068268866712d403f85d1066608945ff8ed30db90cce199832b02521a743e045d180fe17443fb8217044a28722e8c4b50d521e9c2e847f786660cac0918129060e00ba2e8c60d0e1a196473786ee896b12d403f87f7044a085c40744b58fee1e9c03f85d1010a089410b86a9143a18340158659142a133c21084b50bb219dc1358d930cb530c611382b88ba31fdc112821700fe1744407cbff18be19622e8c3b10fee089c11282170f4e0f9403f89c318be089c2268eb502da0894354865920e2203c26784cb0bb21744618825d0cf9317e3068a1c8ba314d433b80c1010217423fbc07f06560c1c3fb808504da09a416f92e122711fde195869d00fe0ccc3d386230fee04a43e082b88fef188c0b68e090b4e19945a647c197fe19623d3c07f025a415410b832d0d3a374c3e041498e72317a03fcf0102921e9c03f822507623aea0a4c3b10f4e01fc10f822702921fd43fb46498cca24720a4cccf00fe087c1d883e50c92089c3d381e3138633b412e8da1029219f429682b885830a6c1604ceda7aa385419192a8999f192403f821f042e4d841438d9321564c2468c826a938b074c57f47f780120b0203fc7a70c920cac3fb807f1ccd0b061f281e319d901fe03f869d0d3209b413482c1049a48d492881428f4f3b0c11282170c920ec47808ccf04ba3aa419681270f4e2ec421891df18091e9e3248ec3042e08947808ccf04ba3aa41968253138a25a43d349c59d86192410b82251e02333c12e8ea9065a3f04666821f07620f9478081e3044e01244e28009053633b64978d54938b0f940f18de1138a35540b48cec938b1d144e28a6a9bc30f946f04ea98d3e0c8c3e085650962441a667cccf065a1aa45d8896908623aa474984b68f4f1e9c5d8843123be158c3728e11024e3b1c4128eb8999f0c8c66787c09d8f1aa45d8860d0c864a82762c2e723513b0e324832b0d3e1a741838ec31ba7374c32c4ec38ac61b949e38ec197d619e275ec4831b7536e624684871b713aee18292df0266040c8394eb98b2e196272bc4891ab11926324821f1cae4cba75bc47b25a233ba72bce57221a03ac15446499e021922620c47920e2032462046498c922ac275ad3610c0e4bbc8014eb39fc62f12324c649044a089c10b89f710323c04757ceaf16832d0458e4eaf928e16b43c24819886a206436b49458cc62512724ce4917d91ce601585d3099e1ce2602c1a520e5192619586990c921b74558464986560ccc7148307176230f4097869d0d32196426584c70b2e192455c8eaf0182301432d8d9304c53abe1268abe987b133c61e4ead8d924972755c4c70cbd146e28d865c9d5310c423384b69d4f16ac4ad407580ea2cfa751c663167d3a6e90d85ca9ce739cc74bcc0b1ac2059c6794ceb99d62dda74acab30cb13a4e234842525413a462d28b2e9caf429c0438047066538f6306869b13fa20921d8c3b105de2f22717cf6d0b2530b69148590983f10647174c1b8b6630b2604cc1f095212742518c1a978b38f45e28c08986330c472b8489093636f2618cdb9181a123c6db48d18c0e446c468802e983f307c24f84971861307e60f84a51bad39e601584529cef1a7c2a48bb10661396e1e482fd0a4d395e60784831821374e6e9841b13ed146628c816c8abf396c2af49f793ee395a72dd20f1cb51f063e085669ceb17cc739d2a51b6930a62eb84f897ff131c4074bfb98522fec3168bfe9cdf133c2ec49ef8cce27ba736c8250cb539ae02a845289c7138c97a4c298c5e30a2275c4eb089939267248d5c9cd300ac01081329ccf3f0c1994e638d9e3d2a5ecc3030d9e2f62604ce3d22bd30168538087025e0cca28cc519180a44f46044e5b92b2168c5ae4e59a2ea458272bcbb10659301689384831809393e06483ea9c93126c6ab4e1586560cb40298e14946f29a44f68dfc8ea72d1c51b46098d9609243048da48e5f1cbc3a98f0c97872f0c22293a50456006a721c97d0cfd38fe2df81909073089c41c4daf8bfe36ba35dc53d0d7538e61dd87c703564e4a71bcab90cfd09ee1d7827a817f021405f45038186140a71ac2a7055109ee188827b1c6700541d34e3184de1c9a716c43913ed107620e8a549c3f3f0453a4e198e1219fa58bcb47162d384e11383529c1b0b041264e0ba38225b2497c9af232a2bea44ac47b0846158a408c305102120fe2ff88948c170dbc49745818d9a160202dc6d500b507c60f88e0a8497182c1254765875e20fa39bc7090e6d1c5e04587648e27152438940798d6e01e20e3c0ff0e2d05ee353817a833b071c0ce406d891e01b216ec01f05b90d562ea83549c17007c9e84c99a3ea326269ac2bb1a6938262fd8a069be7090c1344deb875e47422fdc5fb13f50b9604d82e488ab015422a4de38d3e152c2a489eb065d37864e18da0956b1b5455187f58cca1fd22a6c54d1569376e18186cf06de09241b486a902a6498c4f54dd3844a01541994c5f976227ac1994abb87be032a407c37f13ee203a1a2c085031a36cc3548abb01de03c49e0826b18be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec402e89c3012629dc137828900aa0e041d8805d06fe0bc45bc8ad31536241457f895912121ae46f782fd0e461eb43d787ab0f4621143de9341068239c48bc83f3057604fc2888ee485e3024c53b826f00aa0ec402e837f14220bc456a895b153a1acc56d42f1876201541bf805d0702024c53b826f142209f435689e70e6216942d6816d15b6342454682f1095d2b6e6f782fd0f5a1eac3d187bd06822ad60b483f28e631ab44aa89271bde0bf43d687af105e1e8c42291a126820d04747807912ae08c409e85db0e6225324f3c09300ba01541bf8381126216942d685ab159205b44f38ac294232bec5808aaf14e624dc35685a505fa1c9c57a87ad0f5e20bc3d1884523420d0419f8e8f15fa04f411885db0e61279e3248e1e895f12bc53a49c58cc62aa24e1c9e7265a324a324c60724690f0e3328a06822309bc0c983c2812701541c083b100ba0dfc0888eaf13860f94052829b03c624bc6378a05135e024c59c4469956208fe8f48ca8822301541c0823f08d2058c088823f00aa0dfc2348163156914864e289b288d30ec402e83e500aa0dfc1c0846914d608fc582816d16e228443268ab10abe45046df84930916304c2908dc488d3017402a838102da0dfc8c885ad0c9108fe02e90031d6a1314296925b2612032a02ec23f00b90bc62a287e504032ec48a0411186fe0bc202eccff022201541bf838100ba0c9c10b822504b62f2433e852d1612310202ec111004611a410083b100ba2b6a234c05507020dfc2344c41956a0ae2234cab505e31fd45b8411199fe0154088825f1b1614840114111876201541bf83ad060a2b2c1c082f1064e085c112825b179219f42348ab10036380432e81110bd30a0c3a44469844a1d044f5882500f50bc610083ad004611a4221812f1cda20946f682850cb2099c5d8842109960bc442e8535180e17a2234c05507020dfc55844098a5a10ec671420180aa4d84141840908d20802602c37f028511a612d8cc28403102402a9361050a008c6028201176211a43218259096d3016204805506fe181c91a83810285102602a838106fe400c30392e504aa2f249b0828504a22ac401183ad088604bc73b8a150ac50b662ed87b4847f0c141d8821f04fe211c16c8dea80bb0ec402a837f075a0c14565805d00461f7c3a0843113d501762a3805d0ba60c141d6805507020ec43548327024e209435086d31fc208042048285047e474256dc305075a049c6024acba5ba41ca05cc0b920e51b7636e817302d22f3236ecbef02d6334a257c6cd08da3324090423b8dba08ec2ce8a6a840310c45d8407fa0e2196202ac07f0dce080402a84af0cf60bc41d882c106522b2a233c2f10cf214ac2334acb83ca415a160c085058209a4091812919d912be03f820100aa02141da83ad199e085c6f94485a6ca19e2233c2df133a2acc32e42019e020ec403f83ad076a2b6c23384af138605b4100805507ca1b9c75a8b0513e6089456581fd090927ce197869d060e0c2442e8659005e131403e8ab904c637b432d446780fe0ca48118adb00fe0ed4233444f8cca3822100c44f00fe1b9c02a89f303fa0cbc1848c5f010201f41d683b5095e0ec456d816d138611341f2820093e701fc1d683b5089e12bc1d88adb02da270c22683e51d6a3102227c07f15b60ec402a83ad07ca0ed419481230252113c226816d199a020475a89c304032c144f985350192144c100837c999b317c03f83b515b60ec41d683e5089a05b44e18c41890a2c1683887a718812b6e02a812d15b601fa0fec25d0cf5015603f8055095e07f4582852d206d2c1603f86e71c222c12624cab904c52c16558807f00aa2b6e3768c48895f089c311869d065d0b061978307096907f603f83b5075a0ec4160405580fe0ca4811807f095e0ed43738055199a0ec41d683e5138607f470184ad0d02095c6d081e326ce0dac6aa41fd80fe3334194826903fa12d2043d1e1160a021c25a44b39cd239aa02ac4af00aa01fc19486e709662c1404344b3895e01fc1948ccd096a2b6c0fecded03fa196a257c07f09660cec1948627199a0ec41d683b51a3212d45ca84b50c4e3c040a1871d0dce361c25791511b6f4f1c5f54d878dda13ec160c9c30581346673483e51e02270c0b68c41090a2bdc4f944b380fe04bc1948127199a34646c386e70cf24bb425782df17d612ca6c3cced04d1346655f8ced9bda39b2666c07f19da01fc66683b5075a0cec6674ced876a0eb49b08ccf25da42ac183832e999f4d8497092ec999b01fc37386ed075a0ed462f8ccd0c0e4d8433c8d931a41317e03f83ad076a3ad2624cde30ac90d161d8812d0689303687c802e890b12146064acb95961132606cdb7092630325ffc44b1c59121624f8485181d2b2e42e8452955b4b9c6244aab8e3a2bdc27d4a8b97da395c6ab4a6381920fa2530c4250cb118b6317862d1b0d27ce4f98db91b6e12646de49f39b7e3af46e249e795aa2c041dd8a9c926b14d476c8081032108ee11d8aca8a0f1ae437b8507108508ee11d83c914c62ab2233ce090cca02fe58e938f16e101fe23380bf00fe217440848398bfa1872407c24f0cf517466e585d11bae122c6e6446780fe3e8c03f80bf10220c14354880f1072119c2118e929073203c03f8085017e20440168305097212dc295841b20060b2455c826a901f) (ReplayFast.packedGroup 6 0x8c19886990d3a3a74843865a804b33fc398802524be061402a407b8762050c90a81bf0a5a021481a860b09fe10bc36f8da71c49009639881a3042e01ec01292df027e01ec39881a3044a085c16083030d52094c0a3832d1c7a093c09cc52d0cf9009603d80250346089410b813905820c0c39886a9065e051c30682010407089410b8203065204ca101c32d049e0914101432f80f6068c112821705821cc41298969096a049c582407b85821cc40d1807b065a009493c86650cc63a4448c432d844a085c18186a90da2051c1b4860d02a627aa129c02508d101ee01281a3044a085c09c82c1014e0c0c39883b10d52094c1968969065e0eb496f89f7024e078c3068dfd0d420d8474b807b1ce90cbe0d1821702720894196896905821cc401280a706061aa419781470c1a2ec4582432f9b26094c112821712d22c141d881e312d21aa4093837d0656216c2f98e72865b068c12782c1048a0094112821706061b543548143028e19f45f58e3c86531aa418181470c1a0ec456d4025804a0b040d18731044a085c1968329096a0534593930d06c61a54842865a865b089410b8245049e080c194c1230969080e74187491f25009616081a3044a085c3988025025a067e4b48b0482b70ec40cf815b08aa0914015881107cd00960d182250e62080c0918025065220444128e6d0cb20a0c2658c5b01950ca616080250406048c0d18225042e1cc473690a91c960d8c5ca9386804b080c09181a306520b041968225104a2044122821706061cc4354807b1cda196487c835d004a0e8a196c1a30406048c1128d931cd9080e16087311d061b9c10186d50f81080e233867a834704e416083030e621aa48288fdd065a080c0d186d104d204bc09389e706b109a63688e291fba414419d8a77065e091432e90370a622aca0d1c203065a0b047ee86e70e624144134812f024e068c25a84b384822afa234c6d50285080e160873120a20c0c1018469025e049c4128dfc88d30b0410186d1065a3f743988e2920a204e419d8e69065e29dc26786d5048a40dc5f5846884070cb41608fdd0dda1cc48288139060609a40978127104a16f410185a50a4600b42594523a7021a5c29145a584821692101d051024e04bc41283031c520ec42a387391762090410182810bb116f6160873120a209a4093812f076204e4196882506063f743738e29192a16f412085d987ce3b422dec2c10e6241441348127025e20947ee86ed0b4b25a4291c02f231e1962266c9f90a4509a619682c10e6238a4828813907620cec19784cd003a011c13482450cb60f9c62044cfa06e37fc32e44cd85821cc48288303065a04cc0808e2906760cbc09c83b10cb61a5497f92fb06d10cb61608fdd0e62414436a812d0246115419690370a5a485225ac85d005d11560df83030d52056c1208c4c865b04e43988e290d520ec4160830320a23f7437681bf025a048c19684b5005a183c22a84b39bfe196222ac65908aa165c25944b58e6238a41609051037e04b4091832f1cd912ce8f986d524290cbe6c98e4b25c228441b1432d904a2ac434b8c3b099e1334017824104060a041f38363172a3122195c02f099e0df203dc82500f600ba09cc13905810bc63848e9d0dfa19e44b884de85831b54178805d0e120cac33c8225042e1cc4354832d058225a419786d7143a0ca4364823d0e663cac700865c85831cc4160832b00ba1b542ec832d042e0174354832f8ff21e9c2f6432d80ba1c24354832d06521bbc197865b0cba1a542de86fc865f07ac854432d80ba0ec4476832d0dda1692195c2c100ba0ec439886a91c5223b4197832b0dda12cc09781271cda20946c98659096a24149308abe896b04bc09388250cb239b47148709187a13345d882811572032c33f80ed04c512ce734833b0b4a17b493084b3155612d22f6c70918be1fe433f869525c2196a2d2c92d0bda1692160c05d0e6224d41608e61025a378c4768c97065924d6221805c85831cc436a89350582485249ac7310daa0bc402e87090cf2085c3548935143a1fe462f87a78d2a1e9c482865a943b1c242948a1d0cb61a542f886fc943b392c2f88ea4926b24cc49a84cf0f4d24d61d887090cf2089410b89eb143a048c376892d0bda3a146d9893498bf1fe46ff8ed28e071c2467887029883055c97f4b05992e3a0a53bc30306ca0ec48288e291e3a29da1f0c6cb07c209141b24adb803a054c82e87db07cd2ac62a98241257e080a53bc36914232e5413149e7886a43e46148ee12021219677084f282231f1c0888dee8e630dbc39886d505e20c96432836f00ba1c241d886a913ce1b5c2eb83250ad6159422386970a9625a47368e9d05020f8a4f3c7f90d2a196c32c89058e12137c33c92e1005a37fa432c36f00ba1c240f3832520c91cf62e9873c8e630dbc02e837f0daa1aa417887310286206638486c90e6e21923fcc70910c91cc61b7805d0daa0dfc2ecd2611561110e33985a485e30c141d6805d0d521c243fc83df05e238a410b82250cf22fac2218e6113ee24ec2af444380ba0eb43fc83df0e1219e45f586a90dde1d242ec873724290bc602e83ad095e008c1788443025e20947368659050a2ec426585a59572137a257c25b09bd0bc602e83ad0d521c2437788db0bb21cdc602413f875a04bc40c8bb08127074c4b2405d99fe)) (q (ReplayFast.packedGroup 6 0x49419d8a1487b30ec481181eb15f50d166d48a42852f1a9c2a38655175907ae01183db03d6067c14d41eb87b20ec433183db03d64e641a282970ba62cfc55e86cb188e21e474e8155077209bc7d487ad105e468459d429787b61a9c0f583b11d46115423386cb0e12311c89b81550dfa0a5c906873e88cf1a9c01a913688ab07ac1ed83e18d96408c3848e9d0a0a25f433f8c37047d0d161db89f90d960d121ecc6650cc607ac05383b107b228ec0538f13106a1f0c41687ab0f2a2af43978ae887b7008c1ed866303d62cfc3658709188e1bf459587090b4e0a6c5858a0f17d617bc72143db8cc607ac05383b120461ab4789882d0cca1e543f083db1e2620d43e1882d0f561e541ec83e114761cbc55e442395b213321edc30b07b6108a217d0211d12211a1edc42f18ae0f6c227c11f063e186c8cf442f98ae0e92211c3b113162584810884707720b2c38f43e195ce289c8b88aa887b33c4c41a87c3105a1e544c5897b12d63c6c967916d1e12036c78c43458e120d121dac60714d90d1635381e70ff105560aa865a83d7198c81183b50ca20d1459f870903d63b045a343458ca20ec401190230daa2a045748a3b05ee19944fa82e718ae05b41a282311c8e0f1e3d087950c2e46da1dac663076a2cfc26f82e7053504fe39b813e876b008c3318a3b15021acc36c882d0f2a46dc41a87c310561e7c6fb914505ee199430a8821076a0f046d8917915ba4a049c982b30af6036c76b9332876b2ba41d8d02307622ce499f902307220ec699f829a875b199c4e743a58cca198c4de41cd86f207321c0c5470e710dfe0158c5485e71c44179436f8c1a3aaa1b4c5490fc902f605e871486cb0f046624361a52234821a2c02326f9071e02f81c6865f008c7be432d8bfe32fa194c0e514f10c962e9858320c90c8e13f83a519f5067e9d4819f034600743ef90250d3a069482343219382199c51e43098daa113a183c0210ead0c163ad8c770d010c0e331839083171a942a391df0caa062a160c73d0bd645ba143c5450ea109a62d089fe84cb2b1c5238b4b230e269a129c545087227f4113c44b087228da10fc21f164508962a290531796052c4fe8130843f16845af42178f2a478a101c3b91f51072640d8fcc837f1bb4154419fa752014410841638d9a28ba0adc9cf0cce2a0a07cc1cb01f1055e627901082ab1834381865c829341c432e413f8e121b2411e83090fd61bf2097c5ab126101ee06082db058e267c15284ef0cfd01765cc83d917d642da02acd4b19ba059c5fc4023804601541d6830500ba0dbc3678249238a3a0c7ee8101042e376c96681c9200501760a4805c80ab015409f807b00460c0c366836f049247140a98ddb025e497c53b412f825e2c5209fc02300f60154181836f0d52414410b822511a1015602e8055004501ee011807b027e052402e86cf0492055418191c50d9e0d940ab933d17b215543768e9a8293497c011413f80f6008c09f814900ba1b3c1248155837e2c9c4734149827e01ec01186a90d8e05541818249238a398c5938149027e055403d8023068a182209fc07b00461aa40ad805d06061b3c09f415b80461b1c03d86a902aa0c0c09fc249027d055601183b115e505263038fb722c6108c2ab413f8c0e1982093c68d09e901ee011836f00ba01561d890d703d60f8a011c0231d02008c926805c8047008c09383ad1fba089410b86a9060a01ec0a3836f00aa2094306832d02a61f6c12781298e9219f203dc12706de01540118155075a3f7410b8e83027e01ea093c023075a1aa402e870900aa236c37740e984fe38ca011c02300ba049c074836f02aa01540ad820304d1049e074802300ba0dbc03d805481d3008c02e815500aa058c1b780e9024e04bc09684b5042e12ca074c02300ba0dbc8288217044a067a011c05502521c24011821f076a41fc17380e90d3a094c15440878e121d2471b40238252008c02a830307c21c243a48678804724d402a9261242a01544998023025204b402a870913e6085c50e86788047008c0948709010e0f0c5b8408780aa089c709930b010d00c66068030825301541b781290e1240241324129895e015435481290e1205242ea87b10ddd05261d8802306de0dfc81183250fea0a1a094c3251809037694a84fe80ab0cbc06e81291d020152094d24d01bb008c19780dd060a41fc6188e2881bb0cbc06e80551d020cbc06e805502aa0ca206ec30702aa0cbc83f869d0cb609e41d880dd0d920c2206ec0dd029204a419783b10582055410f83b520fe1a64199827906130f8c74e42c1a49a0ca20a4d24d004633fc197878e8267012c50a40dd8582052418480dd02660134183832103f50c1e47682c082930b04197874b11d903761608309060e1a7c19780dd02920ed447640dda49a0b0419780dd06460c8476280dd00460b0419190230571037601182c1060e1a64197874b01ba1cd415c42c1865e383c011832f20fe0b02198c64d16e90cbe198832e867709f4199433186de29d2197c3810653008c160ccff05710a1e581892f16da26dc56b83c7153d094e38487d70cfd03761438e4b019217c438240258cb6197430684d08047008c012815501ba0172100c02f05a204042c94023804a055402e83b5043e008c38482e71c6a19fa0d1d3a9009a0842011c3b1004a055402e83b5043e) (ReplayFast.packedGroup 6 0x192c264900314a107ae18987d882bb0ebc13f8211013a026c1b78a1f1576045e262865c810f0ebc13f884704220dbc04e8a1f14c60ca2027c0fd03d6013c3848117075e09fc191865d07be1314043411781fa04fc02782ab0e1207ac470807b0352045c548813f21a2057436c8e8d105a20ac3d5823b047a38e45668ac9164a2b4211ec9ad13622c944d4423b94ca2a6490485fd077d05765578a73131e2be457e8af5032a17f429e881f0fde1fc42ed85bb097a3e3208bc13f009e03f4155811680f71c2401a823d226e01ec1f14117949a285c4b68a2b14421acc0ca86d91caa1f1a027c1eb027e08ec08b815d055a03f409f85d712220ee431a92130db220b43ca827f06de0ebc19d871f0596211c3a68205009e3a1c18f89e5153a2a5408a80bb20a62a3219dca7327923a1a156c13f03d608ec0ae833b153a270c4da8ad5055a2daa19dc2891e2620d43e1882d0f2a04fc4e190d1107a37e418d851106760fc41f980db0566070479182d322da1e1c45c88b70ffd0cee5578a73131e2be4156c1951d7d057650d86d9105620d46fb82ad14361b6441687ab149a270c50b896d07f6288208bc23b027e07ac07e815d04fe18d41b792130db220ac41a8df70f860cec08b8a9d22ae3a1c22f820506070844217809d13c9045e09f92130db220b43ca83030db220d43e1882b0f3e37dc41687e10f2a0d1408b8365089e2a1c4718b4f22f22b746d8928121b6453433586690bba13c21b2ca95018e2d221a2c6d9105a25d44d689b113463a1c2fe853b0c360f1219dc13f055b29543e1863514560a245268893112e285c52891791b624a0486d866b0cd2177c772415d84760ab41a2892b027e1ca44e190d1107a3a34953811f02b90ab609f81eb055a0cec54e86b322ae1b643f9845f106a0eec75f89b50f86453a19dc03506763c4c41a87c3105a1e5435690d11d1a0c6c102861507b620842ad8ac286773c4c4168795027e0c0e5778a73018e263a156ca55027e08ec50d86d9105a1eac15688350f8620ac6fb81eb05124adc90f8649142e0d945288db125020fcc335866901b6070444988971d9d08ee0f580fd02aa1324654813f0daa03f4264900324261b6441687ab03d60554184823b068a0c0c899883d0d364e8a184c4c90baa130c18484f70136205c0654309902e1d22181cb01153a455c08887f285b30b646d842ad855a28c2175c27f23a107ae07e813f03d61c2417586d7076e199493080fd0c222d1c13482f3847a19cc1ef808685d703f40f5926106110aae1e991330d361a541ce8e9c83d70bac0f586650db226fc41580fd139a455c74382f7022a1854155406780ce1d9a175c1eb0db220b43ca8665139a25944df80c713f507ae35686b303d50aae38d85371f4d04fe99f813e84cb49845a3413f827e194407e861104ca1c4487691bf00b509961328308827f008c09f4265a4d203f209fc13f0d4e0aac07e85d721d104fe15582f301fa230407e82eb027e09fc3a6836f212602741d58529216d04fe07e83b30e220c0c09f8a9d0d6604fc36c882d0f2a099454e80c7136909963d58795256a09941028aa68607397c348913285e70aac07e813f11822952155c2ab01fa0bcc1fc86970d2a196474c84e1004d0bce09f8072858319944df42ab827e03f43328a0905e6161423b41eb8cca27420aac4c900de1d9434d839c827f008c09f815501fa1c441d986d705d63c4c41687ab201248747438205225a211c13787270f6d055607e871107661b5c36a9009244104fe33280fd1e2620b43ca86ad24d226fc4e68e8705ee399430a8821022a14dc7d385fa81fb008c05f82050cc6416c9cc80fd0c96194454091b70f260bdc59d925f15d22c2c59f864907820b0459740fd817e08147438a80817f408c05f81eb167102fe011813f0cce02fc07e815503d6408c211819f18a5055681183b103d6029c1858afb1e2620d43e1842f096903f681181eb017e04fc1d880a715f60aac07e830306761ac436c882d0f56314c5678b730d960ec462383e11d3a05541dc8cda867707ac8118b588607408c18142ab9e2626bc1558a4e827f008c1ec8667017e07ac811813f0676067c502433ba04607ac4d7833b18a222fc5b9433b8de2276454b8a4f05ee2b3c5ac82c10f261eec73290db022a06ac8328c430f910b066fb879f00f1078641688350f2a1eac3e1872e827f408c0f58c53017f008c1ec80fd204602fc3538667027e1b440f082c108d21bc421187f883c30f6405f80fd204607ac333813f03c20e445b9819f014e07ac8118f13055720b441a87950f561f0c3978ace83c3029c0f5902308ca00d40cf8469067504fe35383b108ce078409f84b283c307ac8118a0516e6132c8a6819f03d6408c2b68acf12aa0aac5b2819503c2101a265c1eb20462a5a09fc19f027d12d60f59023140912ce2e2881888d31b4401a86a7188e19cc38491370dfa032c4be82a90cfe496c9e540fda04607ac52740bfa04607ac1ec80fd0606119c52784690daa2dcc05f8c470e1219cc5f58e4288d3029c789882d106a1e543d587c30e5e11545674467a04607ac4d74455861610ba1edd16d235a3c6a19dc98513720ef4356916d235a1c7a07ec3d903d6408c3338303135e293c54b8b4d0ada047c07e8c57159d07860f08f048557067c01a85450ba641948ef82ab1796))) (q (q (ReplayFast.packedGroup 6 0x6ee3e1879d0f5e1cba0c3c7951e122ada0a1c6d91e261abc59440d1875e09fc7e340cf8bd601a421480d10b2e13447e9902300ae1cd433c867d206e43d4855825d21661c4412789d712021b7c12d801526022efc0c38e5909f2033a068c06901a219f2087c3ff0c45034681180d121561cd2068d02301a217042f5888d0852468c1ff41098d2a1a7498192fe81a3180431181090dce0342084c4290c023f4c32d805713ae42aa068c67900d33f4c811841b0a26441406881bb021e07d48f089071fa6408c02b86a50c02284c2998beb0cb64b8c03486c50d2e04245e485ca8213180481d810906c60de40a141f59fa6408c02b86a50c020d6c2a981f30cb5043e289860120463f4c882841b00ae0a0410e810f1fa6408c02b860103e9087610e824683eb0eec4f281f487771a9410c855283eb07d422e42c5a0b6270a087cfd30502408c300805708361a94087929d0ebd043e7e980d10a26441414086012046015c3528219120e109c08785cb0dca1cd433d874121550a060dd85330c023f4c811851301a217ac14082190956190c34b8513220a241c16285cb0dca36da162c10917d616449e3870d0da50a063ae806926c106ee81182190c023f4c289910520d6151c068870f0ba626ea087c6a11c46043c48340d18a263f4c88280d1083628a42e384b51fa6408c02b860125da3fa44eb83dc81a328a42898fd3220a171c8118057083618042e185eb0d4a120425584b10a662fac973865b058a4f1c14090e10506284c3888907014a0794068858b2535034607b856d0376270c36e80d11b2a305467c8dc9038903461dd80d1028a1d5471587d10e563ca46078c1317f6118a068cbcd19ea33840688d348bd71c247528679145219ea2f2c6ed2291177e17680ca8bb314ac33c416b82d205ac5fb40cf9b06300c6cd8c7d019e368a2e2c29b18a116f67f186788b4b3acc6044583a15619ea267c4cf090e12845f9455b83e6008c11745578e1223241e1c4df047a03cc289899d0cb61a541accd971d390cc61c28410827f03d45b883c30662175c2a28bcb0046450409f81308663008c5298545004e10ac8a080f516e2175c5e58fc10d4e00a4092810512b20d644d98a9b21a61e644018331041a155c503433191a22dd419888388aaf450409285d70a8a2f2c7e0895906b22a6c0118a531366434c3c98ef10206041407a8027191a00a42b686a711a20efc823929d15a6196c7188e1686b315142eb8bcb06d23f044f6835902420dfa1acc5450bae2f2c1b483588aab1b4436585f88a774504806452396862a0c1e08aea8a0b1d64674857319cd13fe57884ff02ca05bc5e344ff95e2208c5de44f992b6249c1e0893689eb303c2458c10899f35a424a8bf08997007473c44c381a60fbc0b38c00897f159c2b586970dca394a25ac0c11f9512ce4b48566835b2ecc0d6848f193911de5718999128225fc51a44698cca24ba233ceeb063d1196014801d045d117e740855e882f029c6fc42b5a0663c7415241ef83de0ad420b41ad835a344c0d68c69193d10de1d98401086d11260a5910a886f32e44cf43b19c460ec2151c7d905450f6e36883da87bb42a432d42538d963a7439a83dd1c95062e8ef818b04a5108e35886af16b5101e300913287f7074c4d443818a8e174c3008c25070220ec4f643f9845e3e3c8e943e3886e11244f643e1942a13da1efc6cf26c2364c66f41ed8a8a19540f643db861e4c5a09dc30d02750f667d384510acd0d1e1878101068d0f4e1859020878b38842f284f8877f183434143bb97de31bc6a68d63019e359a1d8c1ff06650eae18583dd204104ee10a813a8723175c4328c2886cb1b2c37f87f886630cc45904347849247121a2c053045d0cee2ee932a865313145ed42d5861a0b52191c54f005d0b5e7e085d700850ab638487490cfd0aae4b484be84cb0b9c3a6423d8e1219e211dc22f03e63e1a108ce23005d072660581c9190d07ae7538b5282af217432d8285005d04be0978ac2827f175c8298c830dd61dea088c71d02ad013e011804e81fb10ac30e406b9b7e18dc6c4405b8bae260425f404f809e194407e861104ca016c02780fd0222181c8018635226607ac29686490cfa0b2c09f821100d60ab4039406b80d6448c52a42118cca273209fc13f0222016c31a866513bd07ae09f8607009e1944972823113b6271c47a834705ee391c3d08795237227a2088c05b009e192c09f80fd022207ac2968a9914a22ddc8dd82ac83d72c7c02741118c96194407e8ae10a5a4c2433289e3075e09fc04382eb06de07aa02dc2110476013c328861100b604fc07e92610a5a08f4088860726c219f4899826f05960aac3918ad5055b185c38342ab8cca0aac58082d715f10aae17389d2822304fc07e804f0ca2184402d9261047a084411d864b055604445688b770c960b5c5b341118c962b4408887ad1c9a2ee2155c64b15f908ee11d804e847b013c11d86510c22016c07e864b0a5a08f44d893610c9219f413782cb19221c8c4c4863f224508f632584c9200626c211dc6510c22016c07e926101fa04fc328861100b625d411d84c90f9e19245328a9d13862a542878a8c8477192c8018a988423013c328861100b603f493080fd027e013c50b86510c22016c108864b0a5a28ac52893610c9219f4137806b05961c8c8918a248423) (ReplayFast.packedGroup 6 0x294c477870d1d020bbc03483891c2101a67e986010d0233542708535251601a2177d045058109ae16d8a530e1a0b0430093c720460ca41bb884b0e1a0bbc1c381fd04d509de16d8a53137e179c13b432985b63dc452942c18582293a16dc9bf06520b6c7e943298cca293a16dc9bf04ee1b5421e8445244109de3338a3a844f0ebc16d8277133d02be9da893a815b02b4230902304460ca44ea40ad880e02b40578253044e16743248ac8815b029c56886af0db220b43ca80af04a6008c51080ad040a1e0c18f40ad804628840578253044e02b41a98acf043a260a056cabd204602b2057c02314423a0456980af086a2b3c233882d2286089c7408ad30cca275410282e7027202fa233c0a723423c4c568925f15a910d61138e8115a6029c0118a21240634e456882050d5e119a057c0231442089c0578acf0e021d1a057c115044e036405743cd840a02fa194c2270cce41f455e4227844e010c3db8ad2844f010c1298ab71f4616a449841a78bae2f0a089d1ab2045010e0218ad3156e044c49885a323862b22089c0431f462b4a021c043156e16b42d0893115921514811811320a6158c09283288227010c07a85d302261b340fc4113844e010c8118ab715a2193c08982190799044e2e98545005604940a781130d323adc5e74113834e044a1e6ca650a8a0f3465b9023040a1a9482c8287025a180c8cb8a2123322b521e6c315025a2ffc2b342278086408c10285450d4a029c368815126e620fc1e68dfd1c464ae451082f5044e0c6c143879d08e620d42388ad080872adc5678777086a2b4c027848312621edc2d08bd10d4e175c564801f00520c34021937326de05ec2a69246894b04ec5e84483956e10d42d68ad2886b2b3c740843488c32b3c21ac4350dc22abc3868023144229944778ad506ae2754195c20d065510d60278ad2880f3a0456943df970e2eac2448ba6879f35c46b5848917ed0eee083869b21dd0e7e1e7804e869f370467b8c1319120d3c6df439d8aee377a141c6b5224108b63018624812b025425484931b7d02566528c1280cf160c39a40318ece00c421a8547088a10ec033403182aa02542ea87090e221c3437386e300461324801822d0f6a0a141dd82830e3a3ddc02890fb0f1211842139245073a447453781a11f3a0e7c20f803121ce4af468643bb8baa132411685e909ed0e6e97887f72559025611684c907360eec04a439b87360eee2948531133a19ea1cdc1550baa3ce423043718d6e14e486a432988720ffa15ecc47055908be9bb83ba805b00b4010822e84a70af4129835713f50af615e8b4d04a6115c4fd42bd96a2013c101cb51057a2bbc1948ac304a627ec1b88b530046290c1018b4d0cc6311c59582e70559080e39a826f20460814784879326863bc41014371814e0ca4561876f077a0c1c0e084171e2620d43e183f111be094c28888e30c250ca612989fb014e0eac13f83d316a60ee478988350f864eac32e83f1169a0b2c331874d1656026c19442bd84a64cfc4fd425384a6416c5774253857a094c5a987090cca199c5a68b2b0c0219e482284e10c41094e0118a4304a62d445438665169a18048118483040a2d3c38390030cce129459542bd8cca07d45a642539d020f7c5618ad916a60f7c5618665169a199c595825316a2029c37a839b161a4a9a129c665169a18043338b2b16a2029c1ef8ac3066a0a248228735080e217425e82851692094c5a986ad1e26268c41688350fda1f0c25283f5057a074c5218371129512961658c7f0c410af61f883f5057a16e42da81ab0d163a321efce8116a20f7c0118a4287bf029c1c7828905f219945a683df169e1abc36c882d0f2a41a418d44838046290c31182051d0e193c589866720f62caa0e2c3c12241070e5ba8a6b26ce36820d7ca6b1aa906760e181c481f703ec0d7819c88c7497c2fa403b8906140401d857d0eaa1f447df4313803a0c4c823809e88bb16c470043bb8b2e163a1bec5b100290d3e2498579114a19d2083c1350262041c2b1432b8f021c1a183c0a710790b2618585ae849b068419541f194d6013c3a240d394d602861dd84f480b3145c06540558d361a740894037804600dc1c580d300aa095499a837b1bda1c348e1825904a239ec281867d0d2a028402c81f10499016609a8058814313b418380a080b31d5c25b8059005610841be40d3806e0dec6f6805504aa1c348e1838b04b2008c73d86950cfa14ac06984b708820b248328e010cbd0b260988029049b4f1c12640d39c0e11fc0a584be806f008c01b8a5280ab00dc128802308ba1c348d84037806e095426f4037804629540118251006e408c05384a50046408c3258a4e806f008c231825504b20944164837906960d3c51580231242008c35686d9106a1f0c01b92cf00aa288401183d30581015635686d9106a1f0c967902314460f4c4e083f503c60a3c02a4037839e130c0e9805501a600dc60944a5809e295a164d0231bda1ab436c882b0f3e08c40278a2d14324d047238a2305ea4bb432d860f0591118e12a8bc088bb296c51a90230c9a29621eec0a7009d0eee25284931b790d8e2d885f286b700bc4f69288833b16cc0ce42bd857a144479a86f30ce100c60178f3b00610a0682285971841091e35c833f253e39c210ec7e10f2a113a0fad0450e1a46d433d85131571)) (q (ReplayFast.packedGroup 6 0x13c49787451aa903367f086e51f3501960118ff30dc200d47f082e720b2017402980551c82081408a86e5006e477c7e08131020642dc6cc852b0a664dc41e8858504de01940d4831f0f263bc405683ed05f20e4c1dc840f039e033409193231921048e3318b6c80cb06a418f87931de202b402782f919ca0e4a02ec2e7006a3f847e090590dca00dc02a8dcf23be0a841548ded176e0a2c14980c104c6019420781a300ba0faa032c6db070d015617380650862054c3be85610a8a13f4017814f1f5e10c42a284fd1f82054c2e9877d005e053c2b081230dbe4414012827f0cb2386c492805482a710c42a284fd1f8200d43ba827d042a0cca091c0350d4e40c40918fc1006e1b9419885bf080210dc0ee874d04f216141f54123921610c42a284fd1f8200d435385bf0246414c2028125054a0aa40f9802e82471b9420641099d3e393c840900d131a0a9201bc023003a0c3418780370212048c017842126e604c2091c01d0d3a1962084c037009a042201bc0370246014482c4123806e042601a81fa819b119c4d04037803a0c34259801d061a0c3c34e8a150cb1007601b8dfd0c1a183c01a9059003a054c017805103f5007601b854520b237f436886a705aa00742208836806f1b440118dfd0c1e183401b82e7006a1514353876d019900de0a98dfd0a8a439401b86d1179e147403281090586177a066c14b0b0e2fa409840658a8a2f242b1401d82a61b445e784ab003a00a40a986d10646130201bc12302a61b445e784ad003a00a419185510b2612040328103061e00dc01181350d4e10ec2b0843f1f1e4c5401a816b019a1bbc82386fb053a0ad2066c6d102a60c3c98a80f70ada0dcc1eb83d525723d940658657019a10dc5f68d0b033a33420b5c037024601943688153179e008c09a843f00523e3c25590b700ca1b4418781530aa200dc01181350ac21a9c01485930bb63e3c7409315006a04a41dc80a7107a466c37d86ee806f008c01b812302a61b445e784ad003a00a41918065026a10ec05f816b1d0204a20b5c37302a60c3c82e82e118b100de09181530da22f3c25684ab00ca040c08a8023026a10ec21f803706e64f0a01bc153003a1b440148323006e2ae462c40378d4e4ae436881530aa23d6c00e802906462f3c240830f00560db482e81091d02091411e80bf03c600dc52c8b0316f6257484184dd0fba2b5c14793a9141900de05f939b0dba13740a387dd056200dc9ba820d041e0b4c7af878b17aa2f1c3a78274825314844ac412382d6054c00e86d1179e0dfc7ba812904b6048a094c16b0252054c18786d1262904a601189670da200ac00e80290402054c5e7851d06fe05ac03281350252062c231412980523e3c9a48035054a0b1c094416b80ca008c09a8561044a0d1c0b58e031b1505ae0118135044a054c3688bcf0056007401482010a3a092414f414782d605ca091c551061e43c41ed4065805200ac3b680651c8a132c091915306fd048e00e8029028d019618792371226054c014801d00ca1b445e784ad00561db40918f8f219a0944930830905a101961bc815307b600ac00e87db00521b445e782010a3a01946d380cb01de09b20a3c6a507c6187c0a3432388d62f3c1918594897b3fd45e5918d0ac90f461e883a289071474418417397a605cc66c441d883a052c09a92d10a8a38ba20ec41d026911c6603928718110efe1df934888cf252451f8b370faa2b02230d1eb163910f678680ac886b008c0d4441d8a8a104a049c91d0126277a197c057065d101e3868f9a879f3c2405641ab818a06ac78642d1831a0b4492443bf80522f44265438d818616121c4c2f71e6239921c3c02307190dde3438353814e1b62194ce4d0225041e083856a85df133c1e742d58c0e0efa160c031126503c60789228857b0de416a40b98dda02e20c3c6a51b5d050e8348706821f29ec58e81430c023a04185810f1bfa2c640c380a70d621b64811882d040a08a410c879512d20c7c08a905f2046088c39241878c021de45878fe913dd043e0c3860106161a9490a9155021d061e489921482873a048118185040a2c840538143030e20b2135c0a71e25019e033902283df169c12941a9802e4cfc03440bd97b60f4a00bc0bd14a201a40f780171ee2294c0d480a704d506a6303913326c209e46d282bd03520bb4572426b817a29440f78f7114a6181c8998a4d26c209bc0348635015a295420e8f1312da20b40ca87ab072d005e05e8a5100d2005c527804f06ae294a0f7ca3b00d202f45288017058102f605e80690236294c0f78a4f0c9a0b9c5199335273107be08d8a5300d2088c31e411b80d2192c22b8a4e817b18a451580690512224c1358a550d6a02f45298a5d105a20ac41a87ab1bee1e7c3e1811b142e45e46d8866905de02b49678f1b1bde4d040e080db03dd0bbe03493ab009e293a08dc629017a09ac5298a5d106a1f0c4158df714aa1ad451580690512224c44b811b082e3a3c81583f10cd219ac639411b80d20ee41e9841c817b02f438686db146629242d18fa3124102f67d1811b017a142c61f42eb875e0baa08dca2b1242382c0f1811a84d723bc13542c18cc6293a08dc253026a046c655427785ea1a82135ca53145609ac527804f23421b2c62388350f864e6474e8e89055909ae22b806984d60b04300827705b6) (q (ReplayFast.packedGroup 6 0x363c44c40e78fda1eac045808f019a03ec67e80e681f71fb43d588b119fa0332079c08b0112215481488a281db408c074c86d0fda1e54045808f040a0c6c333868b115a16ec82284c91169039e80e88b4819b022c04780cc81cb1eac045808d01ca220c6d6888481cb1eac67e879502262272070c8ad034e22c2068d02910ad0336445901d1121010e066804301a22124011888710c2242407087631c9a434c740889e81c3033402180d11092008c443808910c2046404581b681a7008c43440d19f462422066c9091f46213c01181a910c2074c484808b011204640d987631c9a434c74088a68173008c44540af8046226a050c023002d026643586671141025608e825280f7350c68f86371a750176272906c80af3ed43178eee80a318dc632404981960cd4045808d0cda348c4bc80e101ca0d341a587b280871b84484403d84fe1972019c3d50195008621e81a8802b00dc0108033002a015401e8e8502fe078c0c08e5900a1005602a80210066005401b85451d0a078c0c091df0f0a013c58e804909aa2ce2019c021022a005402a803700660e1c0c1817702560494096805723be1e140278043163a165c5e2404380ca015401b804f017e0b5458e825b00de026402181a916e606d48b540338066015e02a802123ca107c8f38658806700cc010801500aa00dc2a2807b23be02e402487850a8a158c37291df025a04940328055006e1a9c02780bf0efa2ce426a84b503fa03443b6818f0c8e163420a40498b2e191c0ba85911c4e48a42e840338042015401b80330092014658e866300ad012602a91e71aae0124289853501da2fb42508d60809301246ae4033802a31b40108055006e356c0198d5d09ae015c024c04909163562024cd5d007a125c6ab403d88324792019cd5b002a31b4010806500aa00dc01a80331ab23e84079928b01da0aa46aa8bed00a614346ab84d90a46013c24f8b0e8067356c00a8c6d0042019402a8037006a0a2422c84b500a20fa401e80331a8a2fb4024805c80a3116425a83e91aaa014457b817500bb03b4616405188b21a9c5f680510ac2355c54584d900af2c740278b0e80a319dc6a88d61056212547af4021802a019402a80370a8a4164832934900a20694010859100ae0172010c05520b24d248328545006e005402881a50aca3e5c03280351dce008436f805722b2163c34c9073012a02bc0998190812b05b436f80c302fa0284271865880af298c36f84190b2e114402b80bf012a1d94535409598c626ca010c05520b24d242a28037002a41940288ee7034a3e5c03280cd02fa025420c845112fa008204ac0350b1e1a6483983e502da07c404a40a187ca06b438c80a0819b4164832910500aa4d242a28037002a014477381a51f2e019401a80af1d0a22bc70e8fcf00420f6420c858f1cb21a64839816c815f015482c934920ca06940328037006a15142b68a670322012c1ec84190b1e1a6483981090e3234b46cf8d9d195e31f428480fa80bb164460f859280a3419403285f50a3a00dc5318c3900aa41649a481a5245215142b284e7006a01442288057009602fc32c869d20e6034c0b64051883e196200acbb700aa00dc0288293054e017400a8f6d015e01ec72480b9963a013c59040afa3ca043420c80ae802b014402e82a7176e015401b801523ca100c20f84191cb201bc0b64015806e0144096805d05262edc0c7812500ca0a2c94580c3054e013402a80350a8a1a9c8ef8015187202e42c783b1045e00bc2398479082a109403740b98d3216341d1851880bb019401b828b25160a9c5db8055006a0e1c0bb805d23be005461c8cef074630240b6405d806e0e1c0bb828b00aa4794201841f083216442a280551c4e01bc11f4051976e019402a8037006a151405c838720ca416402e83bf1f2e13b4028928b187200bc0d284190b1e1a641d18c0702d902e65db8055006e02e471f905881732edc0f180b900f603340b68b1d25be013c23b40cd9c922a2c0738fa08173078c5db93491f2e13b4028802f08323b9c5df80af9cb224f204cc0370a8a1a9c3668b15062a4ed40ff82a280f704a4027892e80cb00dc05c86a700f600d42c282e900ca02647cc40658d4e00dc05c8065004602ba032c0350b0a1c2c36b81e70efa0e3402a84d1005e411403282e9019a0aa40738e18819b0ba4257870b08223d2470c40b9806a1a9c05c85d7226d02e635386c90a8a067c71180b90ba6433c4dd8c16817309fc02a80350a8a02e437285650ac638cc39a91e50d3a106c03740b984fe3ab40124021806a008484f828680cb00ac1df828680bb14ec82c4055a0b6470c02a8037070e01742208431087e3f04353806503c624bc05c8737127e01ea05cc0b913ca0bac060822681731d141fe40659f82470c03280b900ba015401b8387088210c435381e3025203a42b08ca3020a01ec06641058252078c01a89e5127e0e1c5658cd102ca4e6a074c055006e0e1c011806500ba00d422086a720a61bbc0988709020a03a4066c3e5035d02e6032805d004600d402a8037070e110421885d320ca079c384832503c604c409484bd020a16dc83981ae80cb00dc027405d804641642a2805500ba014c09881010296019401b8fe10dca1b6c1c382e71c82373c7f980cd1b324dc46f68295070e078c70284130b221b2405c83e50386) (ReplayFast.packedGroup 6 0x42404680110e460b2c00e84df015d00760468109002237bc3d68e4d00861c8c001882d0d661e849a080a9001e02d400e91a1237238ea00ec08d021200446f787ad06521c8c16584df121d00460118883011a022c88082052046052a002c0ad114e022c046810900861ab47bc8003105a1e8400780b7016a4d0439180571e25000e01180050006010c0088205009200ec02683ab04d60d4c18588e90d620074479404d80220814002803b008602fc08483ed02ba021a01dc03b002208143d580432046013c07d403b80220814024800500061eac021826b06a61ac401d8cfd117a22c403288b28077222c01b888e8023004401d80050f2a013201dc00500061e5402183ab04d60d4c6f8889a8023000c02180110f561e54084808b007500460088352809b4eac0824049811e022c3f6901d0ab20014001810907da010c09680d10092039c47c826b010d01262ac800502ba03440734005800a008c02680490cce03a2026c20520460014069866302a501260018795008621a48db831b06ee21aa01dc03b0f8e33f4089403b910a46dc44e40118f561e54045808d0d0e0e6418d8884800b000c3d5804301160234011887b0cca23fc00280e506a61a14355868700760e041cc88b4800b000c011804310f6199447f9023040a1e54002801112061abc8db83530ef20262008c023000a21ec33288ff22a60e8402490e2800b0b6c0214003800604241f680a080071eac18b8cfd00060014436866501da03ea002c00500060c5c05c87ab009a0814008803f01f5004605c8003000a1eac67e8043009e00dc45980110876168445540118f5633f42eb87ed0f2a022c04783551cfe0042026c4d30f5633f402183170ab21fb43ca88010116023c18f831b236e0454344868b113a038405380fb0c3a10ac1aa80118b7622d2002c0030f5633f418b88ad0cce21b4331845701f5000e05c87ed0f2a022c04780f3000600440268205063e0c6c08a868b0fbe001433385bb119d0016045808f00090136001812c8023000c07980b90092408c00886650cc621c2024c42b00860c5c3ca820503ee46dc0248011087e02648f8804d10de168443a404d8cce234a024c0430f2a0c6c34491b71002199430e80a710d5004643f866711a9000e0798043062e02e43ca8089011a000c10291b70022111c222843b0476156c0a58403014e31e2008c0b90f2a000c102831f022a1c4c18d868b0bae03cc2b487df0a960ffc008403b8fda022c04785ba800702e42eb80f30f2a000c22386271cfe00ec26480118fda022c04780108077175c3ca84471cfe1fb4045808f185201343ef8011819a1994002c5bb10ed000e05c83690f2a02e408e80f31066202409180030bae00141428b08800704740028285005e25a417b800d0166022c04781150206040418f911d00923c0c770809f0e3a3a8406180031a221f345f08d2b02ce02c2001c10102061a9c02180110006022c32b84e920464a740a586d10d9e1554053933b1206030403d803b00a235046658d3d17ce15f4036403b8d0e1a2401d863881830424045835106ba342c69683ef1a4d00ee006808b00f6330468d8bd71a3a341c0b3803a80a318dc5ef8d0f198e20746944049850a00bc081876d0d4e04241f680430daa022c044871718c2195c1c38c6b14e24a748f8890306a24cec0288c5c800b0bdc00280c1009219b40818133005d0306045808f011a349432f81031049012626284e90c4e052c099802f0206027c1d480c10091052e0aa8042800b175c002814b09d204cc00d4155809e22a20a5c08f011a35e418c8cac800b02240468c7506320012099c0290c1e055a091c0b902461a6c2a58156824702e43ca831d022a3e9a08ec69f05ea0c7408a871303b62792079c109017220d43e1879504fe03cc1b783030bae042413f8205063e0c6c08a82f5208e40841dc83f105961d343c8856909d21972079c7950172010c07980bf040a475418d82f5208e06843fe40f380860f343ca93ab0fda0c6c34580cd0cc6234a066c08b011e16ec47b40b98f56010c07980e9019a233405c88b102aa0474472860120f607bc46340b999fa02e208ec0cd01e603a441a87c311ba02e43f687950116023c099820523060c6a066c0f301d21fb43b0808b011e022480e811d01a2008c09180cc823b022c3b0808900460472099c04302120c5c0738455009d03460aa802301a21eac084808b011a221483087c7072e226c44183b92685048e814885e81d3034c811825301160224011876101d20476444902910b103a6047808b0fda40743b0808901d240a40d440e98f56214c42f8cfd006203a2069c123023a048c33280d301161d84044813282471fb43d581090116023c04688e511aa407447b82c10062243c83088ba81e7198c09180f30295054e333887e8297022c3b080890cce008c4348133a0522142079c4d3025a0814079412d817e010a079c7950ec204b40118133236e03ca099c7ab0212023444c88831bde4eac442412d825a008c3f687ab0212022c0468899019a1a94300822b04364eac213888520c2226c1cc86cb04ed04b6091808b0f561d840448cfd2052219c9d5885682471eac472866710e6008c4458cfd275622c208ec66510e5044e01188828213416c46140d18f561d84045808919fa0342082c043009e22a48db889881f7))))) (q (q (q (ReplayFast.packedGroup 6 0x448c0e292810f7e1e8c00982bb067e0cf491282f50aee295c525808d024202ec2d38a44802714441e086b30cde20543a78efb101a194c2d685a10146072c0a28013060208e472340a3867a0d0417f823881130224337408d8bb611f43dd8df70de20cd402786d526c2310c93c80eb05b22eb40f980be81131ee43fd8089011a018419e4045866a18a4359804f014601144d740a3809e1acc36c88350f860f046fc86690cd626bc86d83f103aa074447d86b30db220b43ca80a123fa01b2022c64f0176028c05f8205008a436c3de8795236e0282022c1d503a223ec59c8023149e1c1c0ef82b30cd20112051c3c10146008c0d48253018e047c3c983891bee18bc37b40a39f8210ec1b49279010a1d5a03dc5070796091c288866f03821fec03d409181b6023e0e0806c80bb1444047404b83de02ea01dc03b08e90116333806c8077012c01d825704aa2dfa01dc05d01c200ec371848500ba011407080bb0d4a1a8c0488b9705ce2dd43288a0a812303d402586910cb22e1c025803b01c238845c180bb0d4a1a9c24680a301ce2e1202ed1cb0d2200ec070872c8097038401d804b1c421b8c80184848097038405d804b09262eaa025c0e1095202ea022c0e1017600ec35286910d1e1a9c3548289008a00b412e91cf049e190423d80de808b0a2401d80910096011402e935301ca2e0407080bb093a2e1a072c0e1007601749a980bb095203a202ec04501c202ec02e8f7701bf0f7c051819b1705028e2438495170101765c98b8f092a2df2022c26101462e2c022805c81471a4432c404b8146012c1308b9e8097028c048804b01c202ec06f8b85175212545d740a38122012c14480e10176028c78f80df81c24f340708c090175028e070803b0dd2028c06f8e21279a13ca06fc261173a098407080bb091a2e82025c0e1017600ec37486a50d4e2e4406f8b8d089a0f1427b8b8f0836123c229804b16f9037e07080bb09322e4a048c09101c202ec01d86e90d4a1a9c07680fb01ca03cc1e2844d020a042406f8b808213128424c8b84820b1a9435380e10dd200ec04880ed01f6039407983c5089a02ec130849d173503ce05d86e90d4a1a9c5d48499094e2e8c0798b8281cb038405d810501ca12745d140fb81da03ec5d5810581c200ec710900326c903ee076809101c202ec01d86e90d4a1a9c5d78bab078a113424b8ba681db038405d849301da2e1c07ac261174103ce22684cb05ba012c1f040ed81c2124405d40e581c21a9434886a701c903ae6298b7081c32ae437185d880770384347803b01c21a9434786e30d4e2e84324900319be19e405d825716fe12845cd80e789c21132070c0e101d61a4437182df1d2a19e2070c10b01c20b7c5f540e182160b7c05d80e1170e039c074c49f174d039e35286a70e921132070c0bb0d4a1a44353849d01c2039622684e10cb1038605d86911702125403f8ba281bf129c5d240d38e9a13bc64240bb81760d5c05d81f51681034671086590c0e09c205dc0d31642034406988eb01be038458e866313d22c840398835105a008c4cb81a915be2c2c10e81bb04a602b401b830b075e00c458c80bb163503860698b47164223ac4f8899b163a01cc41680230ea6087458b8037043d037e06f83b31642034c58e871100e620b401186630352265c585821d0dae094a06fcb4101a7184401180d3066a02bc08781a881a7034c22b89e881a72c8401180af14f61acc30080d30c46037c10283ed24420bdc74391b716461e4c90a839b249e077c47e879f067e176c09e82310c5e297a06fc0d320b64aba069c60123f6199c58540d1809e2c72060c0c105e1033e18887a8819b008c19040c18d7e1b2490a87090d2a36dc11e401d97f6007205cc3e50009016602c8678816f0f3c0d4406b8c5a01aa05ac70906b102ce0fe8622815f411438483c280e70d4c03980af24be108a057c0a700e60d4c35786b10d563c4c10f892b17762d8c14b81f904962f42039c0a71e26110c057803700e603d4058ca090cce2cfa039c0af006e029c789807316e502be05383530d5e3c4c36a92ad03d62ddc0a8846d1eb616048ad40a98d4e388c19783450acd006627090028007000c00c409f8006071a04cc0030e75023e00184f0811b000c87e408b80061f2a044c0030e8501ee0018f1080db000c767406788d2024a02bca630bed01463668280809b254c0e98af880931bc44778b6a8087155c5b5403b84aa337a00ecbfd184e18dc61a401184fe0934823400fa1c638048d9400d864e04d42b0861f00a604c4353929d001a10fc2af400d887e111435386cd06fe0e1c1fb8005819e4112001c043000620b400283530d5e240c902800d0cca23fa006c87b0086000c416800506a61abc48186930086000c416800506a61abc48186b104d623cc01b88e90b4e0ed44654005914e000c420882d0f42010c08486b30db200141e091791b62003431792250086008c08d400d800604243de87a1001e003405b80b3016a19bc40a874f1df608e419e8577156a0512002c043000620b435986d90022240c8d0864f000a155c4874005800a4eac01d801d0aae220201dc557015d007681182050c02022404682f701be199c16584df119641ec46b4011a4be2432002c043021200140088003105a22f43de8b8907e20ee438490d700ce240c8d088ba8023) (ReplayFast.packedGroup 6 0x116034804f017e2c44039401187ba004421a8f1305f2011485d4011802202b201dc0db007500461f680690112184436a8035002a013c1e983b9060e1df4008925500710046185801123aa02fa044c04f0046022410280a700e620b412981a9176a15748a1408980d202fa00dc5d7003501b631a827f017a028c0a484c50a52147a034c04f00da00d403480bb094a07ba036c03500d2013c036803708bd01a601a80a100d20c5c0278089013602e41d7827f23b2330a04dc09b0532038c08b80bc81c70c5c05cc073105a1e5405b4089806a022402780a9840a0b9c59640a1814200d43729008814314b401a8eb1009e029c039882d00d214b427d842b176a08148bd80348113016c036c069009e1b540368ffd040501b6034804f00e620b401a9143040a315c039882d0f2a3c3409740698142013c01a83b306e63c1c1ea87491d3100d682d803480cf172401c40438e1e00e201ac04f006a008c07340358cca25944ef8035015a013c03988350f8620b43d587950536175c0118069076e1cbc05c8a08806b00d430880670cc6013c03988350f8620b43b0866513be259448e83f307ea0ac401180690232010c8a1403b856601b201ac03504a6013c185803b017e022402d866504d202ea044c12105ad00ee332803b009e02a40c280888153008c3088205009e01cc41683a52286475c01240898c22013c16b8379014e007c01885f31b6a01f601c9271141100ee12980358046013c2ac80e680670734016c09702a200ec0168dfb1eb6012a016c097005a00cc36f80350112038c077874c806b00cc45786d50152025c011803b00e620b43ca81510da20f9c1bc863b06ce0bd401a820518460c6c98f9220806b00cc0168035017e0b940f24033812e0af4016803304420b8c05f809d0f1900ce0ee809706ea0544368807d005615445498033273a0dfa03ec097005a00bc2a781dd057e032c237859912ee42da016c02300fa00b2073c66500e620b43f087950daa06a4101844f12c901f626981cf012e00ec0f780bb00e620b43ca876102be0de498f8085022a3c0c03e8a05035226bc18f8291037101f60538665039100b601d809702a21b4405f837908ca00b4611835b00fa063201dc0a9012e054436880370a8a49243f4803b132a0b5c05f40a9812e1b4401180c1006e151405480bf0bae05ec16b40e58b3602ea01dc5d30075038627681be81bf35ec1468c8a81b32f742d98c18807700ec0f640cf80760d92063c03b205902d66c080ac80b7142c02d40838d7a102a02dc023016a020c7e0805b009e312c93c40b5989610ec2eb85630776036202dcc4b12b2020c7e0805b20ea00e493080b4817300ec89b40b5815a2a6c5ae8e5b16f1016e83a8fc124c217cc04180b5046e43b405c80d900b609ec21d8fc100520a14296840926c2044205cc3870252078c6af40b58106013c876903d011902be6a48d050b66351a041c52d015e10ec2eb80230106041a057cfc10876175c27984c7098a061423f8c448107175c21d837901b21bac0958bd10ac6020c120813b160e0e44262898d0cb5020e21d80830a5e12ea051c27f0a3602f2044cbdb059101fe01d814f0b1a084202cc5d500710016025809708ae025c057905b0c0247ec05c803b012e416c36a8005261202bc8118fd3001e180403f91e123f64c1c1ff930512d2279435086d301121db43ba814f20ca16443728c3900b1001630091fb015e12d41f4800481132a9405d400f8076086411182290c02400c75a8429142a4b940b1880f1c4202240074097809e416c046c013152d022601d86e50c0227940b191a3030e4ac2032c2f707821e5a026cf0905f20112024c42d0175011641a87c3105a1eac9678f1b27a64aaa021c097037100e601181a900723a0401c8049135a2a54022905b009a2dac0218039229a329c8e192a480a3036c03640459f4600e2021d05b15f100e682d8af916d205e44d680230352416c0328043017601445b580af16ca00e400f865100e64d0c056882d07721e543d5804480a3008c5b481a9135a019402180bb02f20224300808d0db216843278b5723f601445b3408d804606a44d68b6900ca02240f080ad2756280c33387791669022602180bb135a008c0d48b65007219943288073140620b441a81e110021f0c056827f061600941d78635074e47342178b671bea08142fe80fd0e65010e4d68023035240f40218b65007219940398a0303c202b413f830b004a0ebc1d391cd087637d4399406584a616742d38b57017619245b3806516ca087446c40658c0241ec59a86671fd2280a01cc04f16c900962e283af04fe0b9c4cf80c30049007e56c8013003e02fc02782f324c20224547401f80761c2406080230072175c36b902d003e0fe433c869724f602d415640398026013c0608a83075a01942c440298c1e00a414280cf0072069200fc60f0052007c3be8157076d02262d080ba80270cd40278afb0aae004a022c1ab2055004e0098335009e2dca009c6b30782011400986d91bf220f4815882b106a14440e0879f0f860fc4159807b81b60222009c335009e008c022801305960234050807b04620cd4027867d17922dbc303929116b20d842ce825280f70bdc1e086b30796036c47d807a811b0f0415982af059a141c17b82fd14ae270431a8a2280270f0419a804f0d66)) (q (ReplayFast.packedGroup 6 0x3e007844b088e028429a808504e6319a00ac085267e0052007c019014201dc07380a300ee0284007915281cf18449a48f97142a400a070c07d00cd006600c8076814310fc02d8085088212c403b82e7267e0284133826d0492090c1c380e10555028699f8077088212ac322843109621f6410a80e70aca0aac08080a103c604340c2838681cf0b9c5e4407780ee039c02d843f0151039e03b80e7088a013422b80ed8cce00d203bc0770e1a323c07686e101de03cc07a870d01ee2bf40118fa3035224dc64882f70bfa155c19a90d30cca1e4c4ef879f0d76397403e80c7138503de29680231f4606a44a282f70782149c72e807d0f42085c2b240f581de03b429685571d4503ce07780ed0a5a1c3436d855700ee03cc3318b3281e71c3436d86e115ea008c7d181a9129a45344d440ef8dc201dc0fa80231f4625540d4855701de2dca076c70d0db607d403b80231f46416c0768955017a2d62077cafb229a26ba076c0070aae2ddc57e81a912ae45344d840779d0203b40fa8a97000e14b403b40ed9d022a62075c11501d300cc03e856481cf025c00380a280b3144c3e9403980b2027401c40bb891a02ea071c4890175037e24780ba81af126c05d407180e202ea06ac4a70175033e24a80ba819b128c05d40cb893202ea060c4a1017502fe2d480ba817b168c05d40b988b602ea05ac5b10be900e62e68038814b173c01c409d899200e2049c1a1007101f62e9803880af03045aa400380be000a015c70d00560984708402b9f46380c2b68e8100461c340fa85571cf6384437084bf23be1a5c34c825f04b2149457b8047222604c40138563014a14ac015810309a21bb402b83b90746270a02bc1e30ada155c2f98057013a33ac1b5857919ad015e2b685f30072141402b807d01be024c6be8d7f0b66345a049c1e3051a18644978c7080fb078c2f9809300fa35ba058c57919ed027604e86310ae615e468140579b7e340402b839c813b15cc6c2404f8cc6013a022c2ef017500f623880ba80631d5c022402f816a06a2014c6bd024d006e018827f075e02c41b780b9007a09941d78029013a13a4017801b02060c4a05cc2ed212100c601880b1a75602a60518663009900c60118031010f14b4036c2e70cf900c60188457014500c605d8031007209fc99f9361012e19342fe80b104a601b4102861d100a1f8c05492f880db0ebc172815d00da021a058c42d04a502a600281a8804b198c01240a78cca028a002c0052719028e0028b70814300144ac409b800a04a204bc00516e90236002813e811300145694085800a0ae2040c00514d501ce002899280d300145ae4065800a2bfa02ec0051661013e0028aec809b001459e403f800a268201dc005136500d60028a06805b001454d4025800a2d1200fc00516f1005e0028ac0802700145624011800a261a003c64d0175001600f8005017e00fc003801f000a02fc01a805b00222f4415e8460800f004400f8005017e016c8c84005800a025c039882d0f2a416c1028013000a007c00b9065000d005e00f805b000a00448a08460800f01cc0038025019e00b2002c01f002e03540028073105a1e54102801f0daa10fc30f843506360bd401d8dfd0abd00ee00f843f000a187c1028073105a1e5421a831b05ea029c1bc8dfd030a4a1c003803b237a321c00b8cb102be0bec18f80bb260e0cd482d855907fe0534679804d1ac21b7c74288af0196020472c404d83620cdc4134017800a01cc416879520b60814009c023022a0c7c00b4005803e40f4002400780ba416c00f804d0daa02fc1118015042a00441738013000e2eb426f8c430be602341bc8db48027416c02680bf0446004c053804e800f017482d81e30022013405f8223125e0b9c2408013051235846a9825104be353c5fb82af1a5e035c003405d803e416c008804d017e088c36a801508c1013600f803b006a016c01b801108c1012e6998dc70b66370201dc779003d00ce2a38038805b004482d802d00d213340268348805b0044066401f805a115c00f402d80222a8c00f84570076094c00f8435002200cc02e807300ca218c4c8802d009a012a032c073105a1e5400f8435023e169c18f80a901750176009804e80970ee41e989848067004c0608011154216742d38b61006602ea01dd33f003d00b605386ad003e0a2420b830720561c7c28881c10075007e129801f086a00b481182050b4e02ec0f480f720fa16742d5804b00ba416c4ef866715d1012e2d380bb005a41f406080b0803f00b400f80a70daa4bc44e6907d1901007e016801f14fa012a00fc02d00ca2724333801f14fd01960169023040a030421a8065023e0c7c7458a9c80cb257c333801f12e501760ef814311fa019492782b300b900b6016825280d300443bf404d905a1e54026402d8112169c05d8023005a02fc2328c23010900b62d380bb0112004436a80eb005a07340348a96810b021400886d501d600b498f8191152e0e14009408980222a8a034d2690025013e0088a96808b169405d403580b6001200fd07d00090046331806900222ba41cf8069011200d400f801115d20adc01180ad0072013c039882d0fda022401a803700d201145208a39067625aa00fc01100d2008c82d8a27003e01145544011813602b400883ed003f184400f4011802201a459f409b886a) (q (ReplayFast.packedGroup 6 0x12a015c047005619944e680470056014c03682e7019a031c023804d0056008c05681a912ea248c49340cd808e01b4173802b265a031e02480c701a6211a04fc2350566141a047c5fd019a082410780db013e083417b86b9011e018403191650f4a202430b8638811f036c04780cc813f070417b86b90a2245e442088430f2a20843d18e6515ba058404f876b03b103362fe83c105ee1ae49278db1048e23c464d8ca7041208341078841046a06f406d87951cca3c3c04f936c819702141fd894c8193012448d90091285019e710908b00cd030e2ee802c81831474004800d08fe3e142a48562817f416c4e240a7a0b6029a05ed05b06d502ee82d892e800b1b6c00240b586ae0012059d3c5000902be64780048153416c83940a58bce0012051d14b000902767b98004813739ec00240979ca6001204ac6c500090236361800481131b040024087a0b62bf2042d05b15e9020682d88c480ff416c5754073a0b60f92037d05b07d101a682d893880cb416c49b405da0b6278202cd05b122d015682d89dc80a7416c539404f9ee20012026c38b0009012e82d81e280931c3400240479e02001200dc0c30192145c00d4033800a01f40198563086200347b984832676004201ad06f000900b600281f516e600b40038f7116ed00b601a800d005a00ee7d18004806b001401a81f516e6094c024870d0cca282420380c7006e256c1c584eb1b5500de05f8252806b416c00281f516e6094c02480231d02270c1f28da11b760e2c09b895b003e32ca018c009001a4a1c44a402d92b602f45af402b86f60012013d1c3000900967408004803f02540d4401b95660042007c00f0036007c01280c1006e2f8a012cdd10b6634da00fc0d50196036200dc01b01aa032c60e401b985e03046ea400f8176213406b800e802f4a8c4ad40138012056492085648013006c00286e51ca6175c009830503ea1b8400f81e3001a01f447783630d8a1a643768023004a005c2b08e03003211740048acb09fe251a00bc0050046004c00f86e51ca61b0470888ef00fa175c00686e1097e112400b803100b2011c0158131020625340028af503ea078c1fd8363015e2d644ff820d03510096002800d26a614542248830802700143728e530d2e004c7084009800a23bc3708008803f00143728cb480371b9433c401380360014370838b03c60dec2b0807d0dca003472988ef0d2a0d8c03693531c0613b422e801900de00261f28013267a033c05d804b02e2002200dc005001a158c01386e50046006c1c58449002e394c3608031176e179200dc0050dca384200bc00504be394c3608030802b07d40024013828e00241a74005800a115c0094005802600143bc80ed0099004e00a8023003e028c0d48017002a155c00f80a3004a00b400f80a3006a004a00ac01b002900b6051905b009e007e00a8557003600ec016801f077a02b201dc005001a016c82d8828805b155c00d8005001a00b401d801f00d2143c056402d800a155c029801b0bae003404e8aad0059014e00280330bae027401684db014900e635b86f90bb617740214035800a00340dd83bd108a198c02e86b70a1e1be403e85db1932010a00bc663002d00b604e801180660382002c01101da00140264011800a004481180a88023001411180a8800b014c0518085006a008c0d4801104a6012400285e28023094c02980a3013a400c04b85fd002200b401a802303520be402a807f267e0e3c2ab8081010a0124032800506e200bc01c838280ab155c04292ac8023155c04292ad00aa00440c2809680ab00d4042807f267e0ef495740118d6a008c0d4807f267e00d41c780530146199402a80390df2210442287950f561f0c0088f0d1f5201cc1f892cf0412075a01cc1930bb600e40ca803a80ab00d401181a905f20e3c1ca87ad1c9a015201ac0530146199401a801b0111021602980a30cca021c01a407f802a014e22b805320fa4852008cf0900220c7a02ac0050041014e02a802d086a00340028435001a094c01a86670cca013405180531cca1e6c3f192f90cca10ac7e980a280ab00d43328b0d0145014e04e9044807f0bdc35c83ca801b00348e1808c802b037c051400d801a470c00a40138cc600fa007cd3f1bce16cc6f2400d801a416422593070aae003402a91c30026414c372807d001e014c30f80850d9a467405a8055001a4c1c82986e500fa014c2a2859300fe163a042c00d20a61b9402a9135260e112c03e80132386003c029861f016616f40428189031a16440788c7b0d01021602a800d260e112c82986e500fa004c8e1800f00a6053c98383fe80a7155c8a986230b7a181419691591c4a02d2007d05b070e003a006c0552386004c2a280532046039c2b1800d20b6003e0f1809b1ac2003c066808481cf014c7f08439024a0ffc8114085870e078c04d8d5c80a70154009856100a6189411686950c0a17fc3b68bb10839014e04281010ac2014c5348620810b015441f85610c41015681e91c300b6015404240a7960239c45394037985616cc617401380264c140098037260e28da01bc913002739f4053803700690046008811f0025037e3328034819f32ec65e85b3194102ee6198c1b17c902860508d6d1aea033c5fa40a18142037c05d8bf681432fcc06a8d708033003c7b88076801f01dc00785132005) (ReplayFast.packedGroup 5 0x12431486f1016619e433d801d05be013401b8d8c800310d4001800b0c6e18bc00085fd05ee0cd435a8629007e1bcc19c803310421f9c2bf805c8067012401a8537001a0214019853d00fa019c02f8d00807f000c01f884105ee1e840138079010900fe00080030d6a0bdc2fe88210f2a399408a8035001a021429e80e88007002c0308003000217f417b86690cd61ad41e0806315ba04f406780510bb61ef441085370af6024404685928017000c00082f70cd219ac0058e47078e00fa005c00b00aa094c072805c80ab000400580070bfa0bdc35a800d010a02e431c88071016208439085710685002e00180010bfa0bdc005805907720f240528663017e244402a4033810a14f429c825301d200cc7dd856f0ae2340202cc6b5067e1e843d28821101214dc31c845900b215bc042405f9f7603a202cc0a30bb6091a01ac2530a720172005c001000617f417b86b50c52002c129800901361a5c2b18077206e00d2005c027010a14e441087a1010602d401d805880071994000c3350c521bc40008003002a012433d867905be0134005862f0c6e01fc059801d1bbe00de379806f00d5007628a907114c211e2005c6f1009219ec02682df0cf2002c00e86f312de364200ec33500de3622005c0150006000401d8069009219ec0268047001619a4335862b00be082c103807f01660074042800d006d007617b86b50ada020c06887a1003a363441080710bc214fc2a0809880ff0294333807e80bf0bdc18d87930f3e020c02ec0270109000e00a800105ee19a435a805f0c6608cc02e8add0102393440991b71cca082c0459123015615ec0e580ff0006150c07c40aba24615ec8a69253135600344d2408b8002017c0408e4d23f9020635a866b0cd20004319805d15ba0f0417b87bf10860fcc1f88db103820b3c147831b0f261c6c2bd80ff02d2022a02ec3c100b9017e1e082f71c8e01763d087a30f2a1efc8e340018002005405a805c80170054040400185ee19ac35a83c1018e017c000800b0156459447e87a304261efc3b8936d07e1031e06680c7011a0f0417b86690cd61ad40318e4715ba18cc09e80cf0bb601443de88210a6e164a028c3f300a20fc2066c2f70cd219ac35a80cc819f329c0289122819b00541e0803b016a247c43e80631cb9031e00a80b51401024633280c7010a453405a896280a306f402840638e421e8c42287bf0df20fcc04883f0807f17f417b83c10d6a00fc19f824703821e943d188090f7e18e41f8806300a1031e00a8049010a00ec01180b51242253c195891a8097012c004806d8aca014e34b809a808f0984023404d84aa011a025c0470302)))) (q (q (ReplayFast.packedGroup 4 0x44025800d0016011405e80070175000600880530002012400480970aae159404a869900260df481b80a8802714ac0248ab90cf500460008049001a004c021801101264cec00d84b7088212e44128db68037004c008807d00a6006c036856309c200548f3401b801a00f2009c00d0026006c01e800d01b9004e00685570bed00062ab800080170d8c02280cb0186377c6ec80e31865000601282c5002a013c006800b16b6008c04280ad151a2d7c0d4877316b2495c0008283215e49f46f4809f108a06ec047400b80e60124006800b002600240108fbb003900860048049012e1a5c2b184ab00320082009c00b00e601240068009012e1a5c04485630aca00c400c8012804302c46df40139b7e3eec058400b809610d405680730ab20c5c868800b002600a40178195032e066401685dd007235946e188410f2a02dc010804102de1da41af402d805a40f402d8074805f34c406285dd0aea15dc3d68e51153900a60048049032600bc08a801d815e1592009c04301d2064c08a802e8017176c18b800d06c6002c00980a6801700341b180ad21a2176c18b807300161adc37c801390821e54075802080170034024802d153a40f404e803b16e603045bb801312b617f40a080290ade33d2001c003000200ac01280b5014a00540ad4003804a) (ReplayFast.packedGroup 3 0x167c547400f8002094c00882e70002026c0468557007610cc09c800e8023026c0468665004a00ec48a859f1395003e331802500562a12006c0030f89002e1e08e650f261e546fb879f0f7a45e46d88add07e20fcc00185110566072c03d40098002094c2cf8084800f094c000c049013a000402480470cf5000601d80010062002c00680110aae0d8c025933d0012001c05080191aee051c00b400b801a00442ab83630002002c9b28e21250e003a005c03b001a00442ab83630002012c00480070142117400c8d771ae616cc68a4007801a00442ab8363002a000406580bd0176030c05c80071bbd00262ab80150002)) (q (ReplayFast.packedGroup 2 0x6a40028003010a00440068b5e800700242fe81a9001e00ec003859f0a72004c00180648027155c01d895a8007000c932927e80230124002855700762544042800303be083433180c88013003c0248015007606a4002855712aa0004004800d00ae167c5b0400f801e00040128015151200ec4948049000a) (q (ReplayFast.packedGroup 1 0x155c5bb8007002a021c5b781a900020012003c03b12ad0016005802a8007008c00140018002007a001c0030076000401384328007002400785570092) (ReplayFast.packedGroup 0 0x2780030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30640 : (runProg 6 (evenMask 217) (s30640,get4 s30640 0) p30640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h54 h64 h69 h78 h79 h84 h108 h112 h116 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z5279,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,(R Z6837 u116 116),Z1640,Z1640⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨(R u84 Z184 84),Z4251,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u117 Z1062 117),(R (R Z5457 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,(R Z6995 u28 28),Z1818,Z1818⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4654 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R (R Z5637 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1984 7),(R Z7276 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3260 u125 125)⟩,⟨⟨Z584,(R Z4971 u78 78),Z584,Z584⟩,⟨(R u84 Z1435 84),Z5998,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2226,(R Z7550 u116 116),Z2226,Z2226⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R Z5333 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z6863,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u118 118)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4327,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1124 u118 118),Z5498,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1834,(R Z7066 u116 116),Z1834,Z1834⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z462,(R (R Z4792 u48 48) u112 112),Z462,Z462⟩,⟨Z1320,(R (R Z5691 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2030,Z7332,Z2030,Z2030⟩,Z3339⟩,⟨⟨Z644,(R Z5010 u78 78),Z644,Z644⟩,⟨(R Z1495 u125 125),(R (R Z6562 u28 28) u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2250 44),(R (R Z7739 u28 28) u116 116),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z5372,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,Z6889,Z1753,Z1753⟩,(R (R Z2661 u116 116) u119 119)⟩,⟨⟨(R u71 Z321 71),(R (R Z4442 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5540,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1897 u53 53),Z7175,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3046 121)⟩,⟨⟨Z503,Z4847,Z503,Z503⟩,⟨(R Z1364 u28 28),Z5741,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2099 57),(R Z7391 u119 119),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,Z6741,Z1560,Z1560⟩,⟨Z2330,(R Z7785 u116 116),Z2330,Z2330⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4095 u48 48) u78 78) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),Z5421,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1789,(R Z6922 u28 28),Z1789,Z1789⟩,(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z4562 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1217 120),Z5593,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1951,Z7218,Z1951,Z1951⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z547,(R Z4926 u78 78),Z547,Z547⟩,⟨Z1387,Z5806,Z1387,Z1387⟩,⟨Z2180,(R (R Z7451 u28 28) u116 116),Z2180,Z2180⟩,Z3452⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5241,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1597,Z6773,Z1597,Z1597⟩,⟨Z2420,(R Z7831 u119 119),Z2420,Z2420⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z5297 u48 48) u112 112),Z873,Z873⟩,⟨Z1651,(R Z6843 u28 28),Z1651,Z1651⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5467,Z1076,Z1076⟩,⟨Z1822,(R Z7007 u116 116),Z1822,Z1822⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4667 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5652,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),Z7295,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z594 u108 108),(R Z4978 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1439,Z6030,Z1439,Z1439⟩,⟨Z2233,(R Z7603 u116 116),Z2233,Z2233⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z5344,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R Z6868 u119 119),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨(R u7 Z302 7),Z4347,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),Z5510,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z1838 44),Z7077,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z480,Z4807,Z480,Z480⟩,⟨Z1331,Z5701,Z1331,Z1331⟩,⟨(R u120 Z2059 120),Z7346,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3353⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5022 u48 48) u78 78) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1499 u125 125),Z6634,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2257 44),(R Z7743 u28 28),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R Z5383 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,Z6893,Z1757,Z1757⟩,(R Z2665 u119 119)⟩,⟨⟨(R u71 Z332 71),(R (R Z4486 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5552 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u117 Z1905 117),Z7182,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z3056 121)⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨Z1370,(R (R Z5761 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u121 Z2117 121),Z7408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z5212,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z6750,Z1566,Z1566⟩,⟨(R Z2342 u125 125),Z7797,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4191,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5426,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1794,Z6927,Z1794,Z1794⟩,Z2842⟩,⟨⟨(R u71 Z365 71),Z4587,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5601 u48 48) u112 112),Z1222,Z1222⟩,⟨Z1957,Z7245,Z1957,Z1957⟩,(R u126 Z3205 126)⟩,⟨⟨(R u44 Z553 44),(R Z4939 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1391,(R (R Z5821 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2187,Z7461,Z2187,Z2187⟩,Z3470⟩,⟨⟨Z811,(R (R Z5251 u48 48) u112 112),Z811,Z811⟩,⟨(R Z1604 u79 79),Z6779,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2438,(R (R Z7852 u116 116) u119 119),Z2438,Z2438⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5305,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1658,Z6851,Z1658,Z1658⟩,Z2560⟩,⟨⟨Z247,Z4283,Z247,Z247⟩,⟨(R u54 Z1095 54),Z5476,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u44 Z1826 44),(R Z7021 u119 119),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z431 65),(R Z4737 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5662,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),Z7301,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z598 u108 108),(R Z4985 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1461,Z6082,Z1461,Z1461⟩,⟨(R Z2237 u108 108),(R Z7630 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3551⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z917,Z5351,Z917,Z917⟩,⟨Z1740,(R Z6876 u116 116),Z1740,Z1740⟩,Z2623⟩,⟨⟨(R u7 Z306 7),Z4383,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1857,(R (R Z7135 u28 28) u116 116),Z1857,Z1857⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4819 u48 48) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1339,Z5723,Z1339,Z1339⟩,⟨(R u120 Z2072 120),Z7367,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3372⟩,⟨⟨Z663,(R (R (R Z5037 u48 48) u78 78) u112 112),Z663,Z663⟩,⟨(R u126 Z1539 126),Z6713,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2295,(R (R Z7752 u28 28) u116 116),Z2295,Z2295⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4055 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5398 u48 48) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,Z6898,Z1761,Z1761⟩,Z2680⟩,⟨⟨(R u7 Z336 7),(R (R Z4526 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R Z5567 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1919 u69 69),(R Z7192 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z3060 121)⟩,⟨⟨Z529,Z4875,Z529,Z529⟩,⟨Z1376,(R (R Z5772 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u121 Z2125 121),(R Z7434 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427⟩,⟨⟨Z761,Z5221,Z761,Z761⟩,⟨Z1581,Z6761,Z1581,Z1581⟩,⟨(R Z2347 u125 125),Z7803,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3651⟩⟩,⟨⟨⟨Z159,Z4211,Z159,Z159⟩,⟨Z1044,Z5434,Z1044,Z1044⟩,⟨Z1803,Z6939,Z1803,Z1803⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u71 Z369 71),Z4614,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5615,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1968,(R Z7254 u28 28),Z1968,Z1968⟩,Z3211⟩,⟨⟨(R u44 Z561 44),(R Z4953 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1423,(R (R Z5841 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u44 Z2193 44),(R Z7472 u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3491⟩,⟨⟨(R u65 Z840 65),Z5257,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6785,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2449 u79 79) u112 112),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5321,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z6857,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2576⟩,⟨⟨Z285,Z4291,Z285,Z285⟩,⟨Z1105,(R (R Z5489 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1830,(R Z7058 u28 28),Z1830,Z1830⟩,(R u121 Z2957 121)⟩,⟨⟨Z452,Z4773,Z452,Z452⟩,⟨Z1296,(R (R Z5673 u48 48) u112 112),Z1296,Z1296⟩,⟨(R u71 Z2016 71),Z7320,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322⟩,⟨⟨Z618,(R Z5000 u78 78),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6446 u119 119),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,(R Z7716 u116 116),Z2241,Z2241⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5364,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z6885,Z1746,Z1746⟩,Z2637⟩,⟨⟨(R u7 Z314 7),(R (R Z4395 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1869 u108 108) u116 116),Z7158,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z491 u78 78),Z4832,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1358,(R (R Z5732 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z7375 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z6731,Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z7771,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩⟩,⟨⟨⟨Z87,(R Z4079 u78 78),Z87,Z87⟩,⟨(R u84 Z1004 84),Z5406,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z6906,Z1765,Z1765⟩,(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4554,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5576,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1931,(R Z7200 u116 116),Z1931,Z1931⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z543,(R (R Z4887 u48 48) u112 112),Z543,Z543⟩,⟨Z1381,(R (R Z5796 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2136,(R Z7446 u28 28),Z2136,Z2136⟩,Z3443⟩,⟨⟨(R Z780 u48 48),Z5234,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1588,Z6767,Z1588,Z1588⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z7815 u116 116),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4226 u48 48) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u117 Z1053 117),Z5441,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1814,(R Z6980 u116 116),Z1814,Z1814⟩,(R u120 (R (R (R Z2925 u116 116) u118 118) u119 119) 120)⟩,⟨⟨(R u1 Z389 1),Z4647,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5625 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1975 u118 118),(R Z7264 u119 119),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z577,(R Z4966 u78 78),Z577,Z577⟩,⟨(R u84 Z1428 84),(R (R Z5852 u48 48) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2198 44),Z7506,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3503⟩,⟨⟨(R u65 Z849 65),Z5267,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z6804 u116 116),Z1634,Z1634⟩,(R Z2453 u79 79),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5285 u48 48) u112 112),Z859,Z859⟩,⟨Z1641,(R Z6839 u28 28),Z1641,Z1641⟩,(R u121 Z2541 121)⟩,⟨⟨(R u84 Z186 84),Z4255,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1064 117),Z5458,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1819,(R Z6996 u28 28),Z1819,Z1819⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4655 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5641,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z7290 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z586,(R (R (R Z4972 u48 48) u78 78) u112 112),Z586,Z586⟩,⟨Z1436,Z6002,Z1436,Z1436⟩,⟨Z2228,(R Z7588 u28 28),Z2228,Z2228⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z5334,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z6864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u118 118)⟩,⟨⟨(R Z296 u69 69),Z4331,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1125 u118 118),Z5502,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1835 44),(R Z7072 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z469,Z4799,Z469,Z469⟩,⟨Z1322,(R (R Z5692 u48 48) u112 112),Z1322,Z1322⟩,⟨(R Z2053 u56 56),(R Z7333 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3341⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z5014 u48 48) u78 78) u112 112),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R Z1496 u125 125),Z6602,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2251 44),(R (R Z7740 u28 28) u119 119),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R (R Z5375 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,Z6890,Z1754,Z1754⟩,(R (R Z2662 u116 116) u119 119)⟩,⟨⟨(R u71 Z322 71),(R (R Z4443 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5544 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1899,Z7176,Z1899,Z1899⟩,(R u121 Z3047 121)⟩,⟨⟨Z514,Z4850,Z514,Z514⟩,⟨(R Z1365 u28 28),Z5742,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2100 57),(R Z7396 u119 119),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,Z6743,Z1562,Z1562⟩,⟨Z2332,Z7788,Z2332,Z2332⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4097 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5422,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1790,Z6923,Z1790,Z1790⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z4563 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),Z5596,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1952,Z7220,Z1952,Z1952⟩,(R u126 Z3200 126)⟩,⟨⟨Z548,(R Z4928 u78 78),Z548,Z548⟩,⟨Z1388,Z5810,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z7454,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),Z5242,(R (R (R Z807 u78 78) u79 79) u112 112),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨(R Z1600 u79 79),Z6774,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2423 u48 48),(R (R Z7832 u116 116) u119 119),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z881,Z5298,Z881,Z881⟩,⟨Z1652,(R (R Z6846 u28 28) u116 116),Z1652,Z1652⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5472,Z1077,Z1077⟩,⟨(R u44 Z1823 44),Z7009,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5656 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z7297 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z595 u108 108),(R Z4980 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1440 84),(R Z6062 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2234,Z7605,Z2234,Z2234⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5345 u48 48) u112 112),Z909,Z909⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,Z2614⟩,⟨⟨(R u7 Z303 7),Z4375,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,Z5511,Z1129,Z1129⟩,⟨Z1845,(R Z7080 u116 116),Z1845,Z1845⟩,Z3018⟩,⟨⟨Z481,Z4812,Z481,Z481⟩,⟨Z1336,(R (R Z5710 u48 48) u112 112),Z1336,Z1336⟩,⟨(R u120 Z2062 120),Z7347,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3355⟩,⟨⟨Z653,(R Z5023 u78 78),Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z6646 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2258 44),(R (R Z7746 u28 28) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,Z5384,Z958,Z958⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,Z2668⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4511,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1182,Z5558,Z1182,Z1182⟩,⟨(R u117 Z1909 117),(R Z7187 u119 119),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z3057 121)⟩,⟨⟨Z519,(R (R Z4861 u48 48) u112 112),Z519,Z519⟩,⟨Z1372,Z5767,Z1372,Z1372⟩,⟨(R u121 Z2119 121),(R Z7409 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨(R u7 Z723 7),Z5213,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z6754 u28 28),Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z7798,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4195,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5429,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1796,(R Z6931 u119 119),Z1796,Z1796⟩,Z2843⟩,⟨⟨(R u71 Z366 71),Z4590,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),Z5602,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1961,(R Z7246 u116 116),Z1961,Z1961⟩,(R u126 Z3206 126)⟩,⟨⟨(R u44 Z555 44),(R Z4941 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1392,(R (R Z5822 u48 48) u112 112),Z1392,Z1392⟩,⟨(R Z2188 u108 108),(R Z7466 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3471⟩,⟨⟨(R u1 Z814 1),Z5252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u79 79),Z6782,(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2439,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5313,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1663 1),(R Z6854 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u54 Z2561 54)⟩,⟨⟨Z267,(R (R Z4285 u48 48) u112 112),Z267,Z267⟩,⟨(R Z1097 u30 30),Z5480,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u44 Z1827 44),Z7038,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2952 121)⟩,⟨⟨Z436,(R (R (R Z4744 u48 48) u78 78) u112 112),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5665 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2007 71),Z7302,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨Z599,(R Z4989 u78 78),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6094 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),(R Z7631 u119 119),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z5356 u48 48) u112 112),Z932,Z932⟩,⟨Z1741,(R Z6881 u116 116),Z1741,Z1741⟩,Z2626⟩,⟨⟨(R u7 Z308 7),Z4387,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5516,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7143 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z488 u78 78),Z4825,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1340,Z5724,Z1340,Z1340⟩,⟨(R u120 Z2075 120),(R Z7368 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3373⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5040 u48 48) u78 78) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),Z6715,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z7754 u28 28),Z2310,Z2310⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R Z5401 u48 48) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,(R Z6899 u116 116),Z1762,Z1762⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z4527 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5570 u48 48) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1924,Z7193,Z1924,Z1924⟩,Z3069⟩,⟨⟨Z535,(R (R Z4876 u48 48) u112 112),Z535,Z535⟩,⟨Z1377,(R (R Z5773 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u121 Z2126 121),(R Z7442 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428⟩,⟨⟨Z770,Z5222,Z770,Z770⟩,⟨Z1583,(R Z6762 u116 116),Z1583,Z1583⟩,⟨(R u126 Z2380 126),(R Z7806 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4215,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1046 u53 53),(R (R Z5436 u48 48) u112 112),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1805,Z6941,Z1805,Z1805⟩,(R Z2850 u56 56)⟩,⟨⟨(R u71 Z370 71),Z4619,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),Z5616,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1971 u118 118),(R (R Z7255 u28 28) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3231⟩,⟨⟨(R u44 Z564 44),(R Z4955 u78 78),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1425 84),(R (R Z5842 u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2194 44),(R Z7477 u116 116),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3498⟩,⟨⟨(R u65 Z843 65),Z5258,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2450 u79 79) u112 112),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5326,Z897,Z897⟩,⟨(R u65 Z1692 65),Z6858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u54 Z2579 54)⟩,⟨⟨Z289,Z4311,Z289,Z289⟩,⟨Z1113,(R (R Z5492 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1831,Z7059,Z1831,Z1831⟩,(R u121 Z2961 121)⟩,⟨⟨Z453,Z4775,Z453,Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5680 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),Z7324,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323⟩,⟨⟨Z620,(R Z5001 u78 78),Z620,Z620⟩,⟨Z1481,(R Z6538 u28 28),Z1481,Z1481⟩,⟨(R u44 Z2244 44),(R Z7734 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z5366 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1749,Z6886,Z1749,Z1749⟩,Z2655⟩,⟨⟨(R u7 Z315 7),Z4399,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5531,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7161 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z492 u78 78),Z4837,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1361,(R (R Z5733 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z7380,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨(R u7 Z707 7),Z5196,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z6732,Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7774 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R Z4082 u78 78),Z88,Z88⟩,⟨(R u84 Z1007 84),Z5410,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1773,Z6910,Z1773,Z1773⟩,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4558,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),Z5580,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u54 Z1934 54),Z7208,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R Z544 u79 79),(R (R Z4888 u48 48) u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,(R (R Z5797 u48 48) u112 112),Z1384,Z1384⟩,⟨(R u44 Z2140 44),(R Z7447 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3445⟩,⟨⟨(R Z783 u48 48),Z5235,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1590,(R Z6769 u28 28),Z1590,Z1590⟩,⟨Z2401,(R Z7821 u116 116),Z2401,Z2401⟩,Z3694⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4227 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1054,(R (R Z5447 u48 48) u112 112),Z1054,Z1054⟩,⟨Z1815,Z6985,Z1815,Z1815⟩,(R u120 (R (R (R Z2926 u116 116) u118 118) u119 119) 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z4649 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R Z5632 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1976 u118 118),Z7265,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3247⟩,⟨⟨Z578,(R Z4968 u78 78),Z578,Z578⟩,⟨(R u84 Z1429 84),Z5862,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2202,Z7539,Z2202,Z2202⟩,Z3505⟩,⟨⟨(R u65 Z851 65),(R (R Z5270 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z6811,Z1637,Z1637⟩,Z2507,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5292 u48 48) u112 112),Z864,Z864⟩,⟨Z1646,(R Z6840 u28 28),Z1646,Z1646⟩,(R u121 Z2542 121)⟩,⟨⟨(R u84 Z187 84),Z4259,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u117 Z1067 117),Z5463,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u44 Z1820 44),(R Z6998 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4665 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5642,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),Z7293,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z589,(R Z4973 u78 78),Z589,Z589⟩,⟨(R u84 Z1437 84),Z6010,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2230,(R Z7594 u28 28),Z2230,Z2230⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5339,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z6866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2611 u118 118)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4342 u48 48) u112 112),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z1126 u118 118),Z5508,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 Z1836 44),Z7073,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z470,Z4800,Z470,Z470⟩,⟨Z1326,Z5696,Z1326,Z1326⟩,⟨(R (R Z2055 u48 48) u56 56),Z7337,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3351⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5015 u78 78),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R Z1497 u125 125),Z6610,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2252 44),(R Z7741 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5376,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,(R Z6891 u28 28),Z1755,Z1755⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z328 71),Z4445,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5549,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1900 117),Z7179,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z3048 121)⟩,⟨⟨Z515,(R (R Z4852 u48 48) u112 112),Z515,Z515⟩,⟨(R Z1366 u28 28),Z5752,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2112 121),(R Z7401 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3412⟩,⟨⟨(R u7 Z719 7),Z5209,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,(R Z6746 u116 116),Z1563,Z1563⟩,⟨Z2334,(R Z7789 u116 116),Z2334,Z2334⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4098 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5424 u48 48) u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1791,Z6925,Z1791,Z1791⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 Z363 71),Z4567,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5597,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1954,Z7224,Z1954,Z1954⟩,(R u126 Z3202 126)⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4930 u48 48) u78 78) u112 112),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1389,(R (R Z5817 u48 48) u112 112),Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z7458,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3456⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u112 112),Z5246,(R (R (R Z808 u78 78) u79 79) u112 112),(R (R (R Z808 u78 78) u79 79) u112 112)⟩,⟨(R Z1602 u79 79),(R Z6777 u116 116),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R Z2426 u48 48),(R Z7835 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨Z1654,Z6848,Z1654,Z1654⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4278,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5474 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1824,Z7016,Z1824,Z1824⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5657,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),Z7298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z596 u108 108),(R Z4981 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1443,Z6070,Z1443,Z1443⟩,⟨Z2235,Z7615,Z2235,Z2235⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,Z5346,Z910,Z910⟩,⟨Z1726,(R Z6872 u116 116),Z1726,Z1726⟩,Z2619⟩,⟨⟨(R u7 Z304 7),Z4379,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5512,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1848,Z7112,Z1848,Z1848⟩,(R u57 Z3019 57)⟩,⟨⟨Z482,Z4813,Z482,Z482⟩,⟨Z1337,Z5711,Z1337,Z1337⟩,⟨(R u120 Z2068 120),(R Z7353 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3357⟩,⟨⟨Z654,(R (R (R Z5029 u48 48) u78 78) u112 112),Z654,Z654⟩,⟨(R u126 Z1533 126),(R Z6650 u119 119),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2262 44),(R Z7749 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4022 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5390 u48 48) u112 112),Z969,Z969⟩,⟨Z1759,Z6895,Z1759,Z1759⟩,Z2669⟩,⟨⟨Z334,Z4515,Z334,Z334⟩,⟨Z1184,(R (R Z5559 u48 48) u112 112),Z1184,Z1184⟩,⟨(R u117 Z1911 117),Z7188,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z3058 121)⟩,⟨⟨Z522,(R (R Z4869 u48 48) u112 112),Z522,Z522⟩,⟨Z1373,(R (R Z5768 u48 48) u112 112),Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z7414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R (R Z5215 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z6755,Z1579,Z1579⟩,⟨(R Z2345 u125 125),(R Z7801 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z4199,Z141,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),Z5431,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1799,(R Z6936 u28 28),Z1799,Z1799⟩,(R (R Z2847 u53 53) u56 56)⟩,⟨⟨(R u71 Z367 71),(R (R Z4594 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1224 120),Z5606,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1963,(R Z7248 u28 28),Z1963,Z1963⟩,(R u126 Z3209 126)⟩,⟨⟨Z557,(R (R (R Z4945 u48 48) u78 78) u112 112),Z557,Z557⟩,⟨Z1393,Z5826,Z1393,Z1393⟩,⟨Z2189,Z7469,Z2189,Z2189⟩,Z3472⟩,⟨⟨(R u1 Z817 1),Z5253,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,Z2441,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z5314,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1666 1),(R Z6855 u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u54 Z2567 54)⟩,⟨⟨Z269,(R (R Z4286 u48 48) u112 112),Z269,Z269⟩,⟨Z1103,(R (R Z5481 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1828,(R Z7043 u28 28),Z1828,Z1828⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,Z4769,Z440,Z440⟩,⟨Z1282,Z5666,Z1282,Z1282⟩,⟨(R u71 Z2010 71),(R Z7305 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨Z609,(R Z4990 u78 78),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z6206,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2239 u108 108),(R Z7704 u119 119),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5361,Z935,Z935⟩,⟨Z1743,(R (R Z6883 u116 116) u119 119),Z1743,Z1743⟩,Z2629⟩,⟨⟨(R u7 Z309 7),Z4391,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5519,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1867 u116 116),Z7153,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z489 u78 78),Z4828,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1341,(R (R Z5725 u48 48) u112 112),Z1341,Z1341⟩,⟨(R Z2078 u112 112),Z7370,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3375⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5041 u48 48) u78 78) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z6716,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7766 u28 28) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4063 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R (R Z5402 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,(R Z6900 u119 119),Z1763,Z1763⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨(R u7 Z339 7),Z4531,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5571 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1925,Z7195,Z1925,Z1925⟩,Z3071⟩,⟨⟨(R Z540 u79 79),(R (R Z4883 u48 48) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1378,Z5778,Z1378,Z1378⟩,⟨(R u121 Z2128 121),(R Z7444 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430⟩,⟨⟨Z772,(R (R Z5228 u48 48) u112 112),Z772,Z772⟩,⟨Z1584,Z6764,Z1584,Z1584⟩,⟨(R u126 Z2382 126),Z7809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3670⟩⟩,⟨⟨⟨Z163,Z4219,Z163,Z163⟩,⟨(R Z1049 u53 53),Z5437,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1808,Z6947,Z1808,Z1808⟩,(R Z2851 u53 53)⟩,⟨⟨Z386,(R (R Z4621 u48 48) u112 112),Z386,Z386⟩,⟨Z1235,(R (R Z5618 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z1973 u118 118),Z7258,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z574,(R (R (R Z4959 u48 48) u78 78) u112 112),Z574,Z574⟩,⟨Z1426,(R (R Z5845 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u44 Z2195 44),(R Z7481 u116 116),(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3500⟩,⟨⟨(R u65 Z845 65),(R (R Z5261 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6788,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2451 u79 79) u112 112),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z5327,Z899,Z899⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2584 u58 58)⟩,⟨⟨Z292,Z4315,Z292,Z292⟩,⟨Z1114,(R (R Z5493 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z7061,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u121 Z2962 121)⟩,⟨⟨Z456,(R (R Z4777 u48 48) u112 112),Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5687 u48 48) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2021 71),Z7327,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z621,(R (R (R Z5005 u48 48) u78 78) u112 112),Z621,Z621⟩,⟨Z1487,(R Z6542 u28 28),Z1487,Z1487⟩,⟨(R u44 Z2245 44),(R Z7735 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5367,Z943,Z943⟩,⟨Z1750,Z6887,Z1750,Z1750⟩,Z2659⟩,⟨⟨(R u7 Z317 7),Z4419,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5535 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1871,(R Z7170 u116 116),Z1871,Z1871⟩,(R u57 Z3034 57)⟩,⟨⟨Z493,(R (R Z4842 u48 48) u112 112),Z493,Z493⟩,⟨(R Z1362 u28 28),(R (R Z5736 u48 48) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2095 57),(R Z7382 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R u7 Z710 7),Z5197,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1557,Z6733,Z1557,Z1557⟩,⟨Z2323,Z7777,Z2323,Z2323⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),Z5411,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z6919,Z1787,Z1787⟩,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4559,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),Z5586,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1937,(R Z7213 u116 116),Z1937,Z1937⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z545 u79 79),Z4892,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1385,(R (R Z5800 u48 48) u112 112),Z1385,Z1385⟩,⟨(R u44 Z2151 44),(R Z7448 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3446⟩,⟨⟨Z801,Z5236,Z801,Z801⟩,⟨Z1592,Z6771,Z1592,Z1592⟩,⟨Z2413,(R Z7825 u116 116),Z2413,Z2413⟩,Z3696⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4229,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u117 Z1056 117),Z5453,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,(R Z6992 u28 28),Z1816,Z1816⟩,(R u120 (R (R (R Z2927 u116 116) u118 118) u119 119) 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z4650 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5633 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z7273,Z1977,Z1977⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨Z580,(R Z4969 u78 78),Z580,Z580⟩,⟨(R u84 Z1431 84),Z5954,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2207,Z7546,Z2207,Z2207⟩,Z3506⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,(R Z6816 u116 116),Z1638,Z1638⟩,(R u57 Z2509 57),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R (R Z5296 u48 48) u112 112),Z869,Z869⟩,⟨Z1649,(R Z6841 u28 28),Z1649,Z1649⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z189,Z4263,Z189,Z189⟩,⟨(R Z1070 u69 69),(R (R Z5466 u48 48) u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1821,(R (R Z6999 u28 28) u116 116),Z1821,Z1821⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4666 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5646,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),Z7294,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3291 126)⟩,⟨⟨Z593,(R Z4977 u78 78),Z593,Z593⟩,⟨(R u84 Z1438 84),(R Z6022 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2232,Z7598,Z2232,Z2232⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z5341,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R Z6867 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u116 116) u118 118)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4343 u48 48) u112 112),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z1127 u118 118),Z5509,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1837,Z7075,Z1837,Z1837⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z476,(R (R Z4806 u48 48) u112 112),Z476,Z476⟩,⟨Z1328,Z5697,Z1328,Z1328⟩,⟨Z2057,(R Z7343 u28 28),Z2057,Z2057⟩,Z3352⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5020 u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R Z1498 u125 125),(R Z6622 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2256 44),(R Z7742 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z5381,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z6892,Z1756,Z1756⟩,(R (R Z2664 u116 116) u119 119)⟩,⟨⟨(R u71 Z329 71),Z4475,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5550,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1903 117),Z7181,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3055 121)⟩,⟨⟨Z517,Z4853,Z517,Z517⟩,⟨Z1369,(R (R Z5754 u48 48) u112 112),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z7405,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),Z5210,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z6749,Z1564,Z1564⟩,⟨Z2336,(R Z7794 u116 116),Z2336,Z2336⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4099 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5425,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1793,Z6926,Z1793,Z1793⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5598,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1955,Z7241,Z1955,Z1955⟩,(R u126 Z3203 126)⟩,⟨⟨Z551,(R Z4931 u78 78),Z551,Z551⟩,⟨Z1390,(R (R Z5818 u48 48) u112 112),Z1390,Z1390⟩,⟨(R Z2186 u108 108),(R Z7460 u119 119),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3458⟩,⟨⟨(R (R Z809 u79 79) u112 112),Z5247,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R Z1603 u79 79),(R Z6778 u119 119),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2427,(R Z7846 u116 116),Z2427,Z2427⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,Z5302,Z884,Z884⟩,⟨Z1656,Z6849,Z1656,Z1656⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4279,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1089 54),Z5475,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1825,(R Z7020 u116 116),Z1825,Z1825⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z430 65),Z4691,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5661,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),Z7300,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4984 u48 48) u78 78) u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R Z2236 u108 108),(R Z7616 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3550⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,Z5350,Z915,Z915⟩,⟨Z1739,Z6875,Z1739,Z1739⟩,Z2620⟩,⟨⟨(R u7 Z305 7),Z4382,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5514 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1851,(R Z7128 u28 28),Z1851,Z1851⟩,(R u57 Z3020 57)⟩,⟨⟨Z486,Z4816,Z486,Z486⟩,⟨Z1338,(R (R Z5718 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2069,(R Z7355 u28 28),Z2069,Z2069⟩,Z3359⟩,⟨⟨Z657,(R (R (R Z5036 u48 48) u78 78) u112 112),Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z6682 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u44 Z2264 44) u48 48),(R Z7751 u28 28),(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4023 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z5397 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z6896,Z1760,Z1760⟩,Z2674⟩,⟨⟨(R u7 Z335 7),Z4523,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R (R Z5566 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u117 Z1914 117),Z7191,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3059 121)⟩,⟨⟨Z523,Z4870,Z523,Z523⟩,⟨Z1375,(R (R Z5769 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u121 Z2123 121),(R Z7421 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨Z1580,Z6757,Z1580,Z1580⟩,⟨(R Z2346 u125 125),(R Z7802 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3649⟩⟩,⟨⟨⟨Z156,Z4207,Z156,Z156⟩,⟨Z1023,Z5433,Z1023,Z1023⟩,⟨Z1802,Z6937,Z1802,Z1802⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z368 71),Z4602,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5610 u48 48) u112 112),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1965,(R Z7250 u28 28),Z1965,Z1965⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u44 Z559 44),(R Z4952 u78 78),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1422 84),(R (R Z5838 u48 48) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2191 44),Z7471,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3489⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6784,Z1614,Z1614⟩,Z2444,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R Z5320 u48 48) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),Z6856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2573 54)⟩,⟨⟨Z270,(R (R Z4287 u48 48) u112 112),Z270,Z270⟩,⟨Z1104,(R (R Z5488 u48 48) u112 112),Z1104,Z1104⟩,⟨(R u44 Z1829 44),Z7046,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u121 Z2956 121)⟩,⟨⟨Z446,Z4771,Z446,Z446⟩,⟨Z1288,Z5671,Z1288,Z1288⟩,⟨(R u71 Z2012 71),Z7313,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨Z615,(R (R (R Z4995 u48 48) u78 78) u112 112),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),Z6422,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),Z7715,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5362,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,Z6884,Z1744,Z1744⟩,Z2632⟩,⟨⟨(R u7 Z310 7),(R (R Z4393 u48 48) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R Z5525 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7156 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3030 57)⟩,⟨⟨Z490,(R (R Z4831 u48 48) u112 112),Z490,Z490⟩,⟨Z1355,Z5730,Z1355,Z1355⟩,⟨Z2083,Z7372,Z2083,Z2083⟩,Z3376⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5045 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u78 78),Z6724,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7769,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),Z5403,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,Z6902,Z1764,Z1764⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z340 7),Z4551,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5575,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1928,Z7199,Z1928,Z1928⟩,(R u44 Z3079 44)⟩,⟨⟨(R Z541 u79 79),(R (R Z4884 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,(R (R Z5789 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2131,(R Z7445 u28 28),Z2131,Z2131⟩,Z3441⟩,⟨⟨Z779,Z5229,Z779,Z779⟩,⟨Z1586,Z6766,Z1586,Z1586⟩,⟨(R u126 Z2391 126),(R Z7810 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3689⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4223,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,Z5438,Z1051,Z1051⟩,⟨Z1813,Z6964,Z1813,Z1813⟩,(R u120 Z2924 120)⟩,⟨⟨Z387,Z4627,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5624,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1974 u118 118),(R Z7263 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z575,(R Z4965 u78 78),Z575,Z575⟩,⟨Z1427,(R (R Z5846 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u44 Z2196 44),(R Z7486 u116 116),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3501⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,(R Z6791 u116 116),Z1633,Z1633⟩,(R (R Z2452 u79 79) u112 112),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5330,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z6861 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4319,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1119,Z5497,Z1119,Z1119⟩,⟨(R u44 Z1833 44),Z7063,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z2963 121)⟩,⟨⟨Z459,Z4778,Z459,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5688 u48 48) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2024 u119 119),Z7329,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3333⟩,⟨⟨Z625,(R Z5006 u78 78),Z625,Z625⟩,⟨Z1490,(R Z6550 u28 28),Z1490,Z1490⟩,⟨(R u44 Z2246 44),(R Z7738 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z944 84),Z5371,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1752,Z6888,Z1752,Z1752⟩,(R (R Z2660 u116 116) u119 119)⟩,⟨⟨(R u71 Z319 71),(R (R Z4441 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5536,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1895 u53 53),Z7173,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z3045 121)⟩,⟨⟨Z499,Z4844,Z499,Z499⟩,⟨(R Z1363 u28 28),(R (R Z5737 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2097 57),(R Z7390 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R (R Z5201 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,(R Z6738 u28 28),Z1558,Z1558⟩,⟨Z2325,(R Z7780 u116 116),Z2325,Z2325⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5419,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z4561 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5591 u48 48) u112 112),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u54 Z1943 54),(R Z7217 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z3120 u108 108)⟩,⟨⟨Z546,(R Z4922 u78 78),Z546,Z546⟩,⟨Z1386,(R (R Z5801 u48 48) u112 112),Z1386,Z1386⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7450 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3451⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z5240 u48 48) u112 112),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1594,Z6772,Z1594,Z1594⟩,⟨Z2417,(R Z7830 u116 116),Z2417,Z2417⟩,Z3707⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4231,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1058 117),Z5454,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,(R Z6993 u28 28),Z1817,Z1817⟩,(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩,⟨⟨(R u1 Z402 1),(R (R Z4651 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),(R (R Z5636 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1981 7),Z7275,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨Z583,(R Z4970 u78 78),Z583,Z583⟩,⟨(R u84 Z1434 84),(R Z5990 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2215,Z7549,Z2215,Z2215⟩,Z3517⟩,⟨⟨(R u65 Z854 65),(R (R Z5278 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1639,(R Z6817 u119 119),Z1639,Z1639⟩,(R u121 Z2535 121),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30640 ok30640)
