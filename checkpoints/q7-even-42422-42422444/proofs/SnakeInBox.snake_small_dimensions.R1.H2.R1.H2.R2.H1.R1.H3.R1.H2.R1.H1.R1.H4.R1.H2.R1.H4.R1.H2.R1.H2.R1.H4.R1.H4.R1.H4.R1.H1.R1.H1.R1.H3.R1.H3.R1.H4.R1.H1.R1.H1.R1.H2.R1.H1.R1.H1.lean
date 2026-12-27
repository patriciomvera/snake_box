import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026904286984699928) (lf 828747003763834900) (lf 57349)) (node (lf 35736342749209) (lf 7084324429206577840156) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 1035927976967716918) (lf 5033746499) (lf 5033746499)) (node (lf 131407076245678) (lf 1130485978969063432) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9740205143287027277830) (lf 1035927978913873974) (lf 828753601236353050) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 7896017206044386557996) (lf 15503515811) (lf 15503515811)) (node (lf 5436448837) (lf 8456585274) (lf 5436448837) (lf 5436448837)) (node (lf 1720444884563509310) (lf 1130507970409906202) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940557) (lf 117657073090646) (lf 12348604464) (lf 14026940557)) (node (lf 35737416622125) (lf 1035922479409578028) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 109957605965896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227943) (lf 1130517868430622782) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 7084369463003828371480) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 1035926877456089140) (lf 136901614297269) (lf 136901614297269)) (node (lf 130307497681061) (lf 1026938369496318038) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178845) (lf 8191210127429340741640) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1204357) (lf 85771235835932) (lf 855785094202769428) (lf 1204357)) (node (lf 106113677861009) (lf 85767007715356) (lf 106113677861009) (lf 106113677861009)) (node (lf 13490495621) (lf 1035933474257109050) (lf 13490495621) (lf 13490495621)) (node (lf 811091) (lf 1130488178260787212) (lf 811091) (lf 811091))) (node (node (lf 24740957921293) (lf 125353654517818) (lf 855785095008075808) (lf 24740957921293)) (node (lf 1400875) (lf 963864884029112364) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1026926274868248640) (lf 14966989007) (lf 14966989007)) (node (lf 3350935) (lf 1130517866417356832) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 136348770959450) (lf 122058139484230) (lf 12013723795)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1035937872572366920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 5460866824533992112136) (lf 3375413) (lf 3375413))) (node (node (lf 10805780629) (lf 7379562404179991855128) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 100062672142390) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407143526567) (lf 131948912312410) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 828743704692031500) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 1080958477897957420) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 12013887651) (lf 900805693421453340) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 7114162234) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 1130491477332590612) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 105562176831552) (lf 7453250307880231714852) (lf 253969)) (node (lf 26941055131685) (lf 9150485875051465343020) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 105561572720704) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326221) (lf 1130511269750145062) (lf 3326221) (lf 3326221))) (node (node (lf 99516339658901) (lf 1080990363466727526) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163571364) (lf 864790091615698996) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364451415) (lf 125351037190220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 828744803935240200) (lf 3211583) (lf 3211583))) (node (node (lf 10470252682) (lf 83569326784536) (lf 10470252682) (lf 10470252682)) (node (lf 34638576148527) (lf 8486403093894271664182) (lf 34638576148527) (lf 34638576148527)) (node (lf 8121000009) (lf 1117018059967332448) (lf 8121000009) (lf 8121000009)) (node (lf 3506553) (lf 693631311650439180) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 98965375500340) (lf 936849887629803542) (lf 13221798021)) (node (lf 15369347237) (lf 85768350154780) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 125351037239354) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 1130496975025029142) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 109960491941960) (lf 8191210143922015158310) (lf 1695879)) (node (lf 3288719399) (lf 1026915279752085548) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 9150666030031676768320) (lf 14430134467) (lf 14430134467)) (node (lf 3375385) (lf 138001460478000) (lf 3375385) (lf 3375385))) (node (node (lf 47832447049751) (lf 7895909108658213191704) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 963869282344288308) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 125352782102604) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 738665108900970504) (lf 3342663) (lf 3342663))) (node (node (lf 846764701413228692) (lf 1080947480969609240) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 100062001315894) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826572574823) (lf 1080989262411546724) (lf 69826572574823) (lf 69826572574823)) (node (lf 136348502523915) (lf 855760899175481356) (lf 136348502523915) (lf 136348502523915))))) (node (node (node (node (lf 548869) (lf 1080947482513244184) (lf 6272613642368306118676) (lf 548869)) (node (lf 53328528777233) (lf 7379508363183486566428) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 1080963973644107830) (lf 14161633475) (lf 14161633475)) (node (lf 62129856716849) (lf 1130494775062216712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13490135177) (lf 1080963975187660854) (lf 999900282681540634) (lf 13490135177)) (node (lf 127005875298467) (lf 7379517379178834346028) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 900825483691229248) (lf 1695823) (lf 1695823)) (node (lf 17249018049) (lf 1130517866014703642) (lf 17249018049) (lf 17249018049))) (node (node (lf 936836693155217544) (lf 1035945568885194763) (lf 114354578571312) (lf 936836693155217544)) (node (lf 11215908654132681342992) (lf 1080958476085968940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711868617) (lf 109959619231816) (lf 16711868617) (lf 16711868617)) (node (lf 3162411) (lf 1130525565414785092) (lf 3162411) (lf 3162411))) (node (node (lf 88520954929301) (lf 8412535036313332006936) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622839) (lf 1116991671688314932) (lf 16711622839) (lf 16711622839)) (node (lf 125909249589412) (lf 1117010363385905238) (lf 125909249589412) (lf 125909249589412)) (node (lf 3318163) (lf 936823494653034504) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 999900282278887444) (lf 1204359)) (node (lf 105563922071696) (lf 85770363158556) (lf 105563922071696) (lf 105563922071696)) (node (lf 47833655337027) (lf 105561572507706) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 1130496974353940492) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 9329000506) (lf 999900283084193824) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 94565114003500) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 105561572606016) (lf 16040845519) (lf 16040845519)) (node (lf 3547567) (lf 1130496975964553252) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 125353386082400) (lf 1071971072872398928) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 900818886352912436) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 1080973869248757832) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 6272523563778688778248) (lf 3522869) (lf 3522869))) (node (node (lf 10805780617) (lf 8855301930079440338968) (lf 10805780617) (lf 10805780617)) (node (lf 12953559221) (lf 864791189114060854) (lf 12953559221) (lf 12953559221)) (node (lf 130857387704486) (lf 1117018059967332442) (lf 130857387704486) (lf 130857387704486)) (node (lf 3309935) (lf 7453151215494289850380) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 819754097288069172) (lf 7010510428015306260502) (lf 4630618117)) (node (lf 55528894275619) (lf 9150485866255372320796) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 117654187327546) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800663) (lf 137998641790996) (lf 8523800663) (lf 8523800663))) (node (node (lf 253959) (lf 105562176995392) (lf 765703199339659302) (lf 253959)) (node (lf 1351106279510458404) (lf 1026915279751970860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912791167120) (lf 105561572769856) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260687) (lf 1130525563401519142) (lf 3260687) (lf 3260687))) (node (node (lf 12147957909) (lf 126452293746699) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163456660) (lf 900818887560986676) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825364418591) (lf 136347495645260) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375425) (lf 8191029983444245594120) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 1116976278525280280) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 900819989488533558) (lf 69823216672815) (lf 69823216672815)) (node (lf 1621361844068073544) (lf 1117019159478976608) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3416479) (lf 6272613637970259607564) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 100064886734902) (lf 8191210135125922136086) (lf 319495)) (node (lf 99517413499013) (lf 85769021292572) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979607107) (lf 136347495694394) (lf 58829979607107) (lf 58829979607107)) (node (lf 17249018041) (lf 1130511268676403222) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140957193) (lf 6443073547) (lf 855777391849898026) (lf 1140957193)) (node (lf 4228243499) (lf 1116987273641672748) (lf 4228243499) (lf 4228243499)) (node (lf 1613973) (lf 109957203198024) (lf 1613973) (lf 1613973)) (node (lf 3244315) (lf 138002668585008) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279781031942) (lf 8855139800492854706200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 963869284760207412) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181492323) (lf 126452293746764) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 8191102041038283653128) (lf 3244363) (lf 3244363))) (node (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1080963973643976758) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826438324271) (lf 1080989263351119972) (lf 69826438324271) (lf 69826438324271)) (node (lf 810731504870522904) (lf 999900281742016524) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 8191075026037589147668) (lf 286731)) (node (lf 53330676293657) (lf 819740897981153308) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 1080963974583681078) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153054011731837136) (lf 1130507969201946632) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 221195) (lf 100064887291958) (lf 828753601639006240) (lf 221195)) (node (lf 12416508041) (lf 8412535047308448284716) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 8412616123096857378880) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 1130494776672829472) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 117657073336406) (lf 999903583229689918) (lf 5570207763)) (node (lf 11216124835161333661712) (lf 1080958477025542188) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2039961) (lf 1080973869248675912) (lf 2039961) (lf 2039961)) (node (lf 3309867) (lf 138003608223814) (lf 3309867) (lf 3309867))) (node (node (lf 88520954929289) (lf 900803493190123544) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 864791188308705334) (lf 12416622745) (lf 12416622745)) (node (lf 7449927751) (lf 1035945569153761366) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 8781650052977196253192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 94561892663307) (lf 828747003898052630) (lf 1335435)) (node (lf 2885984291) (lf 864776896805077020) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 109958276907066) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056403) (lf 1130511268005314572) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 9060728890) (lf 936836688792567840) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843434569) (lf 8855401031261475225664) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227913) (lf 1130514568150859812) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029701) (lf 9329000544) (lf 8191237178713918963774) (lf 29138736029701)) (node (lf 1387137825643986964) (lf 1035926877187293236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 1080973870188331080) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 5903624711100845686792) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 900803494800850968) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8412580088802280210486) (lf 12685058205) (lf 12685058205)) (node (lf 7584145509) (lf 1117019159478976602) (lf 7584145509) (lf 7584145509)) (node (lf 3424627) (lf 5682272791614206427148) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 98965375254580) (lf 765694403246637078) (lf 10000343173)) (node (lf 11611185315) (lf 1026906483658948636) (lf 11611185315) (lf 11611185315)) (node (lf 4899512329) (lf 117656200593466) (lf 4899512329) (lf 4899512329)) (node (lf 7986667575) (lf 1130514567077117972) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 109957605818375) (lf 91264163119142) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 94566456328236) (lf 130303739076749) (lf 130303739076749)) (node (lf 131955422724240) (lf 1026926276613275712) (lf 131955422724240) (lf 131955422724240)) (node (lf 3195157) (lf 1130507971483648042) (lf 3195157) (lf 3195157))) (node (node (lf 12147925125) (lf 8456585227) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 9150485879449511854132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967029966) (lf 7114326092) (lf 14967029966) (lf 14967029966)) (node (lf 3547567) (lf 6125039683181291503624) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 963853890255241240) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466742) (lf 1026920777310109750) (lf 12886466742) (lf 12886466742)) (node (lf 1630361895557480490) (lf 8456585312) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 738667309400621068) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 100064886882358) (lf 6272613645666841002010) (lf 1368199)) (node (lf 1368103) (lf 1026906485403975708) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1080989262411497530) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056381) (lf 1130525562327777302) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 126452897726540) (lf 882806693443436586) (lf 2214731785)) (node (lf 7449600047) (lf 1080958476085887020) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 109958276939848) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211553) (lf 16845832262) (lf 3211553) (lf 3211553))) (node (node (lf 819738705199775878) (lf 774702704831594520) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1026919677798645812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 136347898544204) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 882806691161735176) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 1035911485635477528) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118368) (lf 1035927976699232310) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110621361578709332567638062) (lf 9150666050922397696102) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 83572212318232) (lf 5903633724897170210836) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 548899) (lf 85771235573788) (lf 8191102047635353419796) (lf 548899)) (node (lf 87046201075363972919787536) (lf 819740900531290140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495683) (lf 963875879145439290) (lf 13490495683) (lf 13490495683)) (node (lf 140753663541456) (lf 1130525561388253192) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1269899) (lf 9060433978) (lf 8191102054232423186464) (lf 1269899)) (node (lf 11141415048) (lf 819749698637578284) (lf 11141415048) (lf 11141415048)) (node (lf 6375989319) (lf 900825487046672448) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 1130507970812559392) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 9328918618) (lf 999906881764573252) (lf 10403094675)) (node (lf 3557187603) (lf 7379517383576880857140) (lf 3557187603) (lf 3557187603)) (node (lf 6376087627) (lf 1026930673317609544) (lf 6376087627) (lf 6376087627)) (node (lf 3244337) (lf 1130534361910591562) (lf 3244337) (lf 3244337))) (node (node (lf 10268893321) (lf 1026904284635545624) (lf 10268893321) (lf 10268893321)) (node (lf 16711622809) (lf 100061598400566) (lf 16711622809) (lf 16711622809)) (node (lf 61029808365607) (lf 1080981566769725526) (lf 61029808365607) (lf 61029808365607)) (node (lf 3228009) (lf 6051198665889813790732) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7158066364012550996100) (lf 94567328858156) (lf 828750302432985110) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8855301932278463594524) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 6040420410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728691) (lf 1130525561656688652) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 963875882433953856) (lf 765702099828031524) (lf 774698310208405636)) (node (lf 95669055742090) (lf 900814489917128748) (lf 95669055742090) (lf 95669055742090)) (node (lf 62128917192777) (lf 1035933474257322048) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178765) (lf 1130496976098770982) (lf 3178765) (lf 3178765))) (node (node (lf 10268876947) (lf 136347495694347) (lf 936856480001867844) (lf 10268876947)) (node (lf 103916265447589) (lf 7896071253637961613364) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 1026938369496236108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 8191020976244990836744) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 9150485864056349065240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 900819986133090358) (lf 35738356244511) (lf 35738356244511)) (node (lf 7584145481) (lf 131949851967578) (lf 7584145481) (lf 7584145481)) (node (lf 3408249) (lf 5903651734897633214476) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 98965375418420) (lf 101165136478230) (lf 11074117765)) (node (lf 125905692565667) (lf 1116978477548535836) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 7114276922) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781975) (lf 1130488178931875862) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 909828290939273254) (lf 1695889)) (node (lf 1062952877763674252) (lf 8486466138791496826924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 1035933475868033088) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 1130517867088445482) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 136348771008632) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 1026919677798481972) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967029966) (lf 1035953265466703948) (lf 14967029966) (lf 14967029966)) (node (lf 3211591) (lf 720650711867850760) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 1035911484024766488) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 963870382258569270) (lf 1581121) (lf 1581121)) (node (lf 131957302001836) (lf 1035953265735155812) (lf 131957302001836) (lf 131957302001836)) (node (lf 100064618266635) (lf 828755799320117260) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 9739988966106397196292) (lf 100064618610742) (lf 720660607472500762) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 9150666010240467468316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1080990361923141690) (lf 44535388921925) (lf 44535388921925)) (node (lf 140754267504828) (lf 1130494776270176282) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5436088337) (lf 9060728908) (lf 1071957877793341482) (lf 5436088337)) (node (lf 12819226791) (lf 1026915280154820652) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419007622332438) (lf 963880277460566088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 138004682702958) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 810731500911099928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1116991671688233012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 117654858448982) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 999900281473581064) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 100064014630966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957436235982) (lf 136347898544234) (lf 131957436235982) (lf 131957436235982)) (node (lf 963853892201398296) (lf 7010438369321756573716) (lf 963853892201398296) (lf 963853892201398296)))))) (node (node (node (node (node (lf 90117) (lf 1026904287253135384) (lf 7010456383720266088468) (lf 90117)) (node (lf 18143888220177) (lf 7895981168451274506268) (lf 18143888220177) (lf 18143888220177)) (node (lf 13624713411) (lf 8855473083357955145782) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 1130488177992351752) (lf 1974385) (lf 1974385))) (node (node (lf 13490004101) (lf 100064618692662) (lf 765696602269892634) (lf 13490004101)) (node (lf 12282355879) (lf 810742497369554988) (lf 12282355879) (lf 12282355879)) (node (lf 44535388872717) (lf 1117024657037197370) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884026638398) (lf 1130511268944838682) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805715081) (lf 1026938371845161046) (lf 114361557975088) (lf 10805715081)) (node (lf 62126769446959) (lf 8855473077860397006892) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761481) (lf 1035937872303833160) (lf 1761481) (lf 1761481)) (node (lf 3260711) (lf 1130525565012131902) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 7379517368183718068248) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 8855473082258443518004) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 1035945568885276758) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293533) (lf 882780298453483528) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1335429) (lf 85770967449628) (lf 882806691967041556) (lf 1335429)) (node (lf 864779649611399312) (lf 963856087936090140) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907571875973) (lf 105560230330426) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 1130491476795719692) (lf 679987) (lf 679987))) (node (node (lf 24740957888517) (lf 7114014727) (lf 882806692772347936) (lf 24740957888517)) (node (lf 32438747504683) (lf 94564040261676) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040730831) (lf 1035933474257207360) (lf 16040730831) (lf 16040730831)) (node (lf 3416479) (lf 1130525562998865952) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 9060728922) (lf 130854232637510) (lf 14161207443)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 12148170899) (lf 12148170899)) (node (lf 794715) (lf 8855473093253559795784) (lf 794715) (lf 794715)) (node (lf 3391797) (lf 5682227753418909384712) (lf 3391797) (lf 3391797))) (node (node (lf 10268876937) (lf 7896071238244798824472) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 1080963973643714614) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135805726941351) (lf 136347495694426) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162479) (lf 7010429357724455305228) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 828752501456273430) (lf 4630585349)) (node (lf 15235113123) (lf 900805693824106524) (lf 15235113123) (lf 15235113123)) (node (lf 4899528773) (lf 131948912148538) (lf 4899528773) (lf 4899528773)) (node (lf 8121147479) (lf 1130493676355878932) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 105560230330379) (lf 90164651491364) (lf 385041)) (node (lf 26941055131661) (lf 900814491930394668) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595529) (lf 1026926274868412480) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162383) (lf 137999849930790) (lf 3162383) (lf 3162383))) (node (node (lf 10537345173) (lf 1080990361923141643) (lf 10537345173) (lf 10537345173)) (node (lf 846777897163571348) (lf 8855301945472603127860) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364451407) (lf 126450683035724) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 7010438362724686807048) (lf 3277119) (lf 3277119))) (node (node (lf 85772310036618) (lf 1026904284635693080) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638576148511) (lf 900819988146356278) (lf 34638576148511) (lf 34638576148511)) (node (lf 8121098313) (lf 125352782102624) (lf 8121098313) (lf 8121098313)) (node (lf 3539321) (lf 828747003226963980) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1105927) (lf 1080962875944468532) (lf 999900282413105174) (lf 1105927)) (node (lf 12148056197) (lf 1035913683048022044) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 126450683084858) (lf 58829979623499) (lf 58829979623499)) (node (lf 25233924214) (lf 137998776008726) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 117656804573260) (lf 936839987327451174) (lf 1695919)) (node (lf 4228259887) (lf 1035922479141044268) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1080969472141819968) (lf 14430134419) (lf 14430134419)) (node (lf 3490073) (lf 138001863180336) (lf 3490073) (lf 3490073))) (node (node (lf 84022336846697872777953286) (lf 702645111196188696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 963869282746941492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457250336) (lf 126450951569484) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457353) (lf 828753600028393480) (lf 3457353) (lf 3457353))) (node (node (lf 846764701413228684) (lf 1116976278525444120) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 1026920777310224438) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826438324327) (lf 1117018059967381604) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060728843) (lf 76970511958028) (lf 9060728843) (lf 9060728843))))) (node (node (node (node (lf 286727) (lf 1116976279532273688) (lf 828750302298767380) (lf 286727)) (node (lf 53330676293661) (lf 810733699934355484) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 1116992771199942710) (lf 15235375299) (lf 15235375299)) (node (lf 7583965233) (lf 1130496974085505032) (lf 7583965233) (lf 7583965233))) (node (node (lf 7379382255801213173892) (lf 1080963975456096310) (lf 936833390257684506) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 7896026213243641315372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 7896107289032050409536) (lf 5436465227) (lf 5436465227)) (node (lf 17248952513) (lf 1130525562596212762) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 1080981567373705302) (lf 882809992917844030) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1116987273641803820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430052505) (lf 1026930672914923592) (lf 14430052505) (lf 14430052505)) (node (lf 3195179) (lf 1130534361507938372) (lf 3195179) (lf 3195179))) (node (node (lf 84122774184073) (lf 8486322012608304431128) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 98964503085108) (lf 12953526453) (lf 12953526453)) (node (lf 1062975421309026468) (lf 117656200675414) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375457) (lf 999873890375745544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 936830091722801172) (lf 1335431)) (node (lf 105563922038928) (lf 864776895462899740) (lf 105563922038928) (lf 105563922038928)) (node (lf 47834058006599) (lf 109956263641146) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 137998104920076) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 131950724382778) (lf 1071957877122252832) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 94566456180780) (lf 58827831861283) (lf 58827831861283)) (node (lf 1071978771065200842) (lf 963875879414054976) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3383707) (lf 137999715532836) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 125351037239307) (lf 1071978769453793374) (lf 1220629)) (node (lf 1482805) (lf 963869282075623476) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 1117002666804592712) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 630578717843881992) (lf 3359031) (lf 3359031))) (node (node (lf 12416458905) (lf 864774699795087384) (lf 12416458905) (lf 12416458905)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (node (lf 135255434215590) (lf 125352782102618) (lf 135255434215590) (lf 135255434215590)) (node (lf 3482023) (lf 7674512144379207122956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 819754097556504628) (lf 7231871356900223533078) (lf 2483200005)) (node (lf 55528894341157) (lf 900805695837372444) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528713) (lf 1026938369496236090) (lf 4899528713) (lf 4899528713)) (node (lf 8523800631) (lf 138001058529300) (lf 8523800631) (lf 8523800631))) (node (node (lf 385055) (lf 105562445430848) (lf 828755801064947750) (lf 385055)) (node (lf 95119232770189) (lf 1035922479140929580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360086160) (lf 8486529200181396406336) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 1130534359494672422) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626117) (lf 136348502524010) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 900818887963639860) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 8456454220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408193) (lf 5903651732698609958920) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 963853889181499416) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 963870381587398710) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 126452293746784) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 828750301761896460) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 864791193341919286) (lf 909809593067552790) (lf 581639)) (node (lf 125905692565637) (lf 1080949679992864796) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8456503354) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140754200477880) (lf 137998776188950) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731789) (lf 9328918604) (lf 93463186374698) (lf 2214731789)) (node (lf 7449468971) (lf 94566456442924) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 109957605851208) (lf 14094467220) (lf 14094467220)) (node (lf 3277083) (lf 138003608223792) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 702645113209454616) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 98962489688116) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181459523) (lf 131948912394316) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 765686706665242632) (lf 3260747) (lf 3260747))) (node (node (lf 2214846487) (lf 1026904286380720152) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1116992771199811638) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291535) (lf 1080990361923174502) (lf 69826438291535) (lf 69826438291535)) (node (lf 819738704125280280) (lf 1071957875780075532) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 548875) (lf 819740903148535836) (lf 6272631656766815633428) (lf 548875)) (node (lf 87045020344130017658339344) (lf 7084369465202851627036) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953832472922519257092) (lf 1116992771602710582) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140753663541484) (lf 137997836664840) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 352267) (lf 109960223064122) (lf 7231871362397781671968) (lf 352267)) (node (lf 12416491657) (lf 8486322023603420708908) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 900825485704495168) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 1130496975696117792) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 6443188231) (lf 1071961177267748926) (lf 1812127763)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 16711753881) (lf 1117002666804510792) (lf 16711753881) (lf 16711753881)) (node (lf 3440941) (lf 138004682096710) (lf 3440941) (lf 3440941))) (node (node (lf 101715631349911) (lf 83567984459800) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622837) (lf 900819985864540214) (lf 16711622837) (lf 16711622837)) (node (lf 7449927719) (lf 1035945570495938646) (lf 7449927719) (lf 7449927719)) (node (lf 3391845) (lf 5534689831825006821388) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 94567328596012) (lf 6125039690877872898070) (lf 1335443)) (node (lf 3422855203) (lf 8412580074508629049372) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 1080973869248479290) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056371) (lf 137998105100300) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 9329164346) (lf 999887084515278880) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 963875881829974080) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260681) (lf 1130517866685792292) (lf 3260681) (lf 3260681))) (node (node (lf 83417800140907063963435012) (lf 131950455947360) (lf 936853181466984510) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 98963160514612) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 1117002667207360584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506487) (lf 828743704423596040) (lf 3506487) (lf 3506487))) (node (node (lf 32437539397651) (lf 8412616101106624823320) (lf 32437539397651) (lf 32437539397651)) (node (lf 12684992669) (lf 8486367065097252634678) (lf 12684992669) (lf 12684992669)) (node (lf 8121016421) (lf 126452293746778) (lf 8121016421) (lf 8121016421)) (node (lf 3539315) (lf 5903633720499123699724) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074084997) (lf 963869285364187188) (lf 828755799991205910) (lf 11074084997)) (node (lf 12148056227) (lf 1035913683047907356) (lf 12148056227) (lf 12148056227)) (node (lf 5436416009) (lf 6443188282) (lf 5436416009) (lf 5436416009)) (node (lf 16712130791) (lf 1130517865612050452) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 109960223260744) (lf 855785095410728998) (lf 1187979)) (node (lf 846771849111306380) (lf 963864884297777196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1035933474525855808) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 1130511270018580522) (lf 3227925) (lf 3227925))) (node (node (lf 6641530511650192507012) (lf 9329164394) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578646) (lf 900818889976905780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827030) (lf 131948912312396) (lf 1827030) (lf 1827030)) (node (lf 3195205) (lf 6272613635771236352008) (lf 3195205) (lf 3195205))) (node (node (lf 2214830101) (lf 8855401009271242670104) (lf 2214830101) (lf 2214830101)) (node (lf 12886466734) (lf 1035927976699068470) (lf 12886466734) (lf 12886466734)) (node (lf 16175177957) (lf 1117024657037197408) (lf 16175177957) (lf 16175177957)) (node (lf 3473791) (lf 6272640659568023879692) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 720660605996105754) (lf 1122313)) (node (lf 56628540203047) (lf 1035913683316555804) (lf 56628540203047) (lf 56628540203047)) (node (lf 13826089098) (lf 1117018059967332410) (lf 13826089098) (lf 13826089098)) (node (lf 2105581) (lf 1130534358420930582) (lf 2105581) (lf 2105581))) (node (node (lf 3288473609) (lf 126450682920971) (lf 101166478835754) (lf 3288473609)) (node (lf 11745452199) (lf 1116987273641721900) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1080973869248512072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244321) (lf 138002266783818) (lf 3244321) (lf 3244321))) (node (node (lf 963853893275631750) (lf 8412490000317058220056) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 1035926877187604532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 117654187360342) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 101164197134344) (lf 3211601) (lf 3211601))) (node (node (lf 4228112411) (lf 1080947480969691160) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151800) (lf 100062672453686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332299202606) (lf 1080990362862747750) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 864774700399067160) (lf 6124994653782087483412) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235721244) (lf 765693303735009300) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 819740902544556060) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571876035) (lf 105559156588602) (lf 125907571876035) (lf 125907571876035)) (node (lf 140753663525072) (lf 1130534357481406472) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1400971) (lf 9328869434) (lf 828755800662294560) (lf 1400971)) (node (lf 101166211170440) (lf 864785690750566444) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 963875879145537600) (lf 7449731143) (lf 7449731143)) (node (lf 3285391) (lf 1130511269347491872) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 126453166162010) (lf 1071964475802632260) (lf 12013707411)) (node (lf 3959873587) (lf 819754093328646196) (lf 3959873587) (lf 3959873587)) (node (lf 6376087579) (lf 8855464086054305038408) (lf 6376087579) (lf 6376087579)) (node (lf 3260721) (lf 1130525566220091472) (lf 3260721) (lf 3260721))) (node (node (lf 12416393367) (lf 83569997725720) (lf 12416393367) (lf 12416393367)) (node (lf 9150449853405433594008) (lf 100062001053750) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 56631493189671) (lf 125351037239386) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309929) (lf 6124985642184786214924) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 94567328907308) (lf 720658408449245206) (lf 1089541)) (node (lf 12013838499) (lf 864776898818342940) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 6443073594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1126035161941164210) (lf 1130534357749841932) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 774704907278172292) (lf 105559156588551) (lf 828755800930730020) (lf 774704907278172292)) (node (lf 94569476931722) (lf 8486403088396713525292) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750363153) (lf 105560230543424) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195149) (lf 137999849750566) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626131) (lf 136348770959456) (lf 1071978764487606342) (lf 99516339626131)) (node (lf 103916265447573) (lf 864790090944610356) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690001951) (lf 1035945568885194828) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440955) (lf 5903633718300100444168) (lf 3440955) (lf 3440955))) (node (node (lf 85232590831888008332066826) (lf 900803496814116888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 7896107283534492270646) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121016393) (lf 1035953265466703968) (lf 8121016393) (lf 8121016393)) (node (lf 3424633) (lf 6051225687487578062860) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 855785094336987158) (lf 13221601413)) (node (lf 125906229436579) (lf 85770363306012) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 131948912263226) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 1130491477466808342) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1080973870792310856) (lf 936849888703545382) (lf 1433739)) (node (lf 1062952877763625100) (lf 963864885371519020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761491) (lf 1080969471202246720) (lf 1761491) (lf 1761491)) (node (lf 3277079) (lf 1130525563669954602) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 6346382606463792283672) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 1035926877187440692) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 125351439925324) (lf 6510338129) (lf 6510338129)) (node (lf 3227975) (lf 7674566185375712411656) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 83571340165144) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 8412679167994082541622) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 8855473108646722584676) (lf 1957999) (lf 1957999)) (node (lf 9060319243) (lf 7010528436916257636364) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 79791760533807327459983364) (lf 100062001020939) (lf 6272631660065350516762) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 1116978477951549468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436448843) (lf 126452293746746) (lf 5436448843) (lf 5436448843)) (node (lf 69826438225983) (lf 1130496975293464602) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 117656804606038) (lf 7453340383171314171946) (lf 5436219409)) (node (lf 16040452263) (lf 8855464070661142249516) (lf 16040452263) (lf 16040452263)) (node (lf 14967038163) (lf 963880277863219272) (lf 14967038163) (lf 14967038163)) (node (lf 3227941) (lf 1130511271360757822) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 810731502253277208) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 98964503003188) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806309) (lf 1080981565830021206) (lf 6778806309) (lf 6778806309)) (node (lf 3359063) (lf 1071957875511640072) (lf 3359063) (lf 3359063))) (node (node (lf 6375858207) (lf 1116976278928293912) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620096901280) (lf 1026920777712959542) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 131957436235950) (lf 1117024657439916144) (lf 131957436235950) (lf 131957436235950)) (node (lf 83572212580376) (lf 8191029990041315360788) (lf 83572212580376) (lf 83572212580376)))))) (node (node (node (node (node (lf 155653) (lf 1035911486239457304) (lf 693635711173345300) (lf 155653)) (node (lf 35736342732825) (lf 774704904257503260) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 9150620988537844842550) (lf 14161584323) (lf 14161584323)) (node (lf 7584211025) (lf 1130491476527284232) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268844169) (lf 100062672109579) (lf 7010528444612839030810) (lf 10268844169)) (node (lf 15503581351) (lf 8486313016404165951532) (lf 15503581351) (lf 15503581351)) (node (lf 5436448781) (lf 131949851967546) (lf 5436448781) (lf 5436448781)) (node (lf 14093884494345342271550) (lf 137999044624410) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14026940553) (lf 1026938372113596502) (lf 122058139484208) (lf 14026940553)) (node (lf 35737416605713) (lf 9150620983040286703660) (lf 35737416605713) (lf 35737416605713)) (node (lf 2040023) (lf 109958277054536) (lf 2040023) (lf 2040023)) (node (lf 3309863) (lf 1130534361105285182) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527685140) (lf 7896026202248525037592) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184567) (lf 1035926878798266420) (lf 136902151184567) (lf 136902151184567)) (node (lf 129757741859012) (lf 117654858498134) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211615) (lf 7674728314962298044424) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597573) (lf 85771235885084) (lf 101165002440724) (lf 1597573)) (node (lf 88521156264080) (lf 85767947239452) (lf 88521156264080) (lf 88521156264080)) (node (lf 15369543813) (lf 1080969471201902650) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 1130493675819008012) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42334217805837) (lf 9060565050) (lf 101165807747104) (lf 42334217805837)) (node (lf 32438613270563) (lf 1026915279751823404) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972619) (lf 1080969471202000960) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 1130534359092019232) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 9329164378) (lf 999910180299456586) (lf 12013756563)) (node (lf 12282388643) (lf 819754095341912116) (lf 12282388643) (lf 12282388643)) (node (lf 745549) (lf 9150620998433449492552) (lf 745549) (lf 745549)) (node (lf 3424565) (lf 5903588682303826657288) (lf 3424565) (lf 3424565))) (node (node (lf 12416393365) (lf 8412580072309605793816) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814563866) (lf 1116992771199549494) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135255904018658) (lf 8456503386) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244399) (lf 7231790286609372577804) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 94566456066055) (lf 747680004737122326) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8412616103305648078876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 136347495530554) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 1130494775867523092) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 105562445267008) (lf 936849888569327652) (lf 647185)) (node (lf 24741897609229) (lf 94564040409132) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 1035933474257371200) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211535) (lf 1130514568285077542) (lf 3211535) (lf 3211535))) (node (node (lf 99516071190661) (lf 1117019160485757030) (lf 99516071190661) (lf 99516071190661)) (node (lf 828761849185206420) (lf 900818886621462580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451359) (lf 7114276940) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 675614715594063880) (lf 3309887) (lf 3309887))) (node (node (lf 10403070090) (lf 1035911484024651800) (lf 10403070090) (lf 10403070090)) (node (lf 69823216705591) (lf 8855337975369133785142) (lf 69823216705591) (lf 69823216705591)) (node (lf 1621361844068073572) (lf 126450951569504) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3187075) (lf 7010456379322219577356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 1116991672695062580) (lf 1071957876451164182) (lf 73735)) (node (lf 15369412773) (lf 1026906483659112476) (lf 15369412773) (lf 15369412773)) (node (lf 58829174300739) (lf 7114326074) (lf 58829174300739) (lf 58829174300739)) (node (lf 17249018103) (lf 138001058545686) (lf 17249018103) (lf 17249018103))) (node (node (lf 927837190414745734) (lf 6040420363) (lf 999890383050162214) (lf 927837190414745734)) (node (lf 7449485359) (lf 94565114265644) (lf 7449485359) (lf 7449485359)) (node (lf 1728709) (lf 1116998269160849472) (lf 1728709) (lf 1728709)) (node (lf 3162395) (lf 16844898352) (lf 3162395) (lf 3162395))) (node (node (lf 84023517438318590189256710) (lf 8412417942723020161048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 8412679166894570913844) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 1080990361923141708) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 747672309632122888) (lf 3162443) (lf 3162443))) (node (node (lf 846763051944411276) (lf 83571340214296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 1035927976699183158) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076833839) (lf 125352782151780) (lf 61030076833839) (lf 61030076833839)) (node (lf 702645113813434392) (lf 101164465569804) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 548871) (lf 83571944439832) (lf 7010483405318030360596) (lf 548871)) (node (lf 35736342700049) (lf 810733701276532764) (lf 35736342700049) (lf 35736342700049)) (node (lf 1017928978064244931) (lf 100064014712886) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 132507192107217) (lf 137997836484616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1138699) (lf 1116992772206690358) (lf 828752502127362080) (lf 1138699)) (node (lf 12416508069) (lf 819749696221659180) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 900825484630753344) (lf 5436465223) (lf 5436465223)) (node (lf 141303889133760) (lf 1130534358689366042) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1543675923) (lf 1117010364392734806) (lf 104465953243198) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 94566456573996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 2040009) (lf 1035937872303882312) (lf 2040009) (lf 2040009)) (node (lf 3244331) (lf 138002265882694) (lf 3244331) (lf 3244331))) (node (node (lf 101715094462613) (lf 819738703521300504) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 9150666023434607001652) (lf 106115288703129) (lf 106115288703129)) (node (lf 129757741613220) (lf 8486529212276024311894) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408225) (lf 7674755336560062316552) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 85771236130844) (lf 999880487445512212) (lf 1597575)) (node (lf 1335331) (lf 7896071240443822080028) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 109957605818426) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 138001058463756) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098442) (lf 136348502523962) (lf 8191210140623480274976) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 7379562415175108132908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 963875879816708160) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 138001058660388) (lf 3178761) (lf 3178761))) (node (node (lf 29138736029715) (lf 126452897726560) (lf 882809985267433534) (lf 29138736029715)) (node (lf 169328347856932) (lf 98962489425972) (lf 169328347856932) (lf 169328347856932)) (node (lf 630813) (lf 109959619362888) (lf 630813) (lf 630813)) (node (lf 3408183) (lf 630578719320277000) (lf 3408183) (lf 3408183))) (node (node (lf 12416393353) (lf 900803493458673688) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 864791190053584950) (lf 12953559197) (lf 12953559197)) (node (lf 135255904018598) (lf 126450951569498) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359091) (lf 8191020978444014092300) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 98965375107124) (lf 747680006213517334) (lf 4630683653)) (node (lf 55528894275589) (lf 85767947386908) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436416069) (lf 1035945568885194810) (lf 5436416069) (lf 5436416069)) (node (lf 7986798679) (lf 1130507970007253012) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 109960223096904) (lf 7453250308979743342630) (lf 647199)) (node (lf 130303739125901) (lf 1080958476085723180) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422773392) (lf 1026926275271098432) (lf 131955422773392) (lf 131955422773392)) (node (lf 3326223) (lf 138000118186026) (lf 3326223) (lf 3326223))) (node (node (lf 10537312389) (lf 136348770959466) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 125351037239372) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440961) (lf 828747002958528520) (lf 3440961) (lf 3440961))) (node (node (lf 2214830107) (lf 963853889584152600) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372719) (lf 100061598548022) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098570) (lf 131948912394336) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 900819990092513334) (lf 936831191234428950) (lf 1122439)) (node (lf 125906229436549) (lf 1116978477548699676) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 1035953265466703930) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105595) (lf 1130514567211335702) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 125351037075463) (lf 909820588183650346) (lf 3288473613)) (node (lf 4228243495) (lf 1026915279752134700) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1026930672914759752) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 138004682096688) (lf 3293467) (lf 3293467))) (node (node (lf 118209782161559) (lf 7379472332187444281368) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 1116991671688183860) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 1117024657037197388) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 74771488702472) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 8855473066865280729112) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 100064014581814) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438291503) (lf 1117019159479009382) (lf 69826438291503) (lf 69826438291503)) (node (lf 819738704393715736) (lf 936825693676290060) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 6272640663966070390804) (lf 286739)) (node (lf 87046200935750735069642768) (lf 7379517370382741323804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 900825483422728250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507124990160) (lf 1130514566271811592) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 614411) (lf 109960491499578) (lf 747685503771656224) (lf 614411)) (node (lf 101166211170440) (lf 819749697295401004) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 8855337980866691924032) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 137999447097376) (lf 3219847) (lf 3219847))) (node (node (lf 5570224147) (lf 9060483162) (lf 107764488126532) (lf 5570224147)) (node (lf 3691421747) (lf 819754092120686644) (lf 3691421747) (lf 3691421747)) (node (lf 136353804779672) (lf 109959619280968) (lf 136353804779672) (lf 136353804779672)) (node (lf 3178801) (lf 1130517869235929162) (lf 3178801) (lf 3178801))) (node (node (lf 10805780631) (lf 83568923983896) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 100060658876470) (lf 12953526425) (lf 12953526425)) (node (lf 6912794663) (lf 1080981565830152278) (lf 6912794663) (lf 6912794663)) (node (lf 3539301) (lf 5682263784414951669772) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 963864887586111532) (lf 6272613643467817746454) (lf 1597587)) (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1117002666804314170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 1130514566540247052) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 900825487650652224) (lf 6272640672762163413028) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 900814488574951468) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843418185) (lf 105559559454784) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 1130525563267301412) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 136347495694343) (lf 999903577189695550) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 7379562419573154644020) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 117653784674380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 666607516339306504) (lf 3522871) (lf 3522871))) (node (node (lf 50031738724379) (lf 900803495471939608) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 6913040457) (lf 131948912394330) (lf 6913040457) (lf 6913040457)) (node (lf 3252619) (lf 6272568601973985820684) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 98965375369268) (lf 7453250300183650320406) (lf 13221568645)) (node (lf 15369281699) (lf 85769021128732) (lf 15369281699) (lf 15369281699)) (node (lf 12101424440460528091144) (lf 125351037190202) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712130775) (lf 1130525562193559572) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 109960491696200) (lf 882806693175001126) (lf 1187975)) (node (lf 1062952877763674276) (lf 963864884700430380) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6107619411) (lf 8855473088855513284672) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 138000118366250) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 1117024658312331376) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 98962086920244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827022) (lf 136347495694412) (lf 1827022) (lf 1827022)) (node (lf 3342661) (lf 828750301493461000) (lf 3342661) (lf 3342661))) (node (node (lf 88521223397525) (lf 963853891597418520) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550638) (lf 1080963973643862070) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175177901) (lf 131949851967584) (lf 16175177901) (lf 16175177901)) (node (lf 3506559) (lf 828753600296828940) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40133852209157) (lf 100064886997046) (lf 828750302701420570) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 8855473069064303984668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624688778) (lf 125352782102586) (lf 13624688778) (lf 13624688778)) (node (lf 2105533) (lf 1130491477735243802) (lf 2105533) (lf 2105533))) (node (node (lf 5435957257) (lf 9329000524) (lf 936849888971980842) (lf 5435957257)) (node (lf 12819226795) (lf 94566456492076) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 1117002666804346952) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277089) (lf 138002669437008) (lf 3277089) (lf 3277089))) (node (node (lf 7896026202252887867526) (lf 8486276976612030644248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 98963160825908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 1026938369496268886) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 909828288926007304) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 1116976278525526040) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 1080963973644025910) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192058063) (lf 1117019159881777254) (lf 132507192058063) (lf 132507192058063)) (node (lf 900803497418096664) (lf 6272568606372032331796) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1106053) (lf 963856091224653852) (lf 7010528441314304147476) (lf 1106053)) (node (lf 106113677893785) (lf 864776894657544220) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369543875) (lf 105559559241786) (lf 15369543875) (lf 15369543875)) (node (lf 974947) (lf 1130484879725854732) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 9060483130) (lf 101165807566880) (lf 1663115)) (node (lf 12349390984) (lf 900814488306401324) (lf 12349390984) (lf 12349390984)) (node (lf 7449862223) (lf 105559156686912) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 137999447277600) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 9329000538) (lf 111063023042630) (lf 14161191059)) (node (lf 3959840787) (lf 7896026217641687826484) (lf 3959840787) (lf 3959840787)) (node (lf 6107521051) (lf 9150611991234194735176) (lf 6107521051) (lf 6107521051)) (node (lf 3309873) (lf 1130534362313244752) (lf 3309873) (lf 3309873))) (node (node (lf 88520954912905) (lf 1116976278525132824) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 1026920777309962294) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029808136231) (lf 126450683084890) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342697) (lf 6272559594774731063308) (lf 3342697) (lf 3342697)))) (node (node (node (lf 872488965) (lf 1035922481624170540) (lf 7453205264187376533526) (lf 872488965)) (node (lf 15235063971) (lf 900805692481929244) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 125351037075514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 1130485979774369812) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 105562176749632) (lf 7010528450110397169700) (lf 139275)) (node (lf 95668988559498) (lf 900814490588217388) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553310987325458780586000) (lf 1080969471202115648) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 138001058676774) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 9060728928) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701903) (lf 1080981565829988428) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473723) (lf 6124994647185017716744) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897477251082) (lf 963853888912982040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 900819987475267638) (lf 35738356211743) (lf 35738356211743)) (node (lf 8121098341) (lf 125351439925344) (lf 8121098341) (lf 8121098341)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 1035926879402246196) (lf 882806692101259286) (lf 11074183301)) (node (lf 12148121765) (lf 963856088607408156) (lf 12148121765) (lf 12148121765)) (node (lf 14027399305) (lf 136347495645242) (lf 14027399305) (lf 14027399305)) (node (lf 16577650871) (lf 1130493676490096662) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 999900283486847014) (lf 1695883)) (node (lf 1433647) (lf 963864886713696300) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1116998268758081600) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 1130534359763107882) (lf 3293463) (lf 3293463))) (node (node (lf 47832447000599) (lf 7379400274593406222360) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091735) (lf 98963160662068) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338081) (lf 1080989262411497548) (lf 6510338081) (lf 6510338081)) (node (lf 3260743) (lf 8191075019440519381000) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638221) (lf 1026904284635856920) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 963870382929657910) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856929895) (lf 9150621013826612281444) (lf 62129856929895) (lf 62129856929895)) (node (lf 9328869383) (lf 765688907164893196) (lf 9328869383) (lf 9328869383)))) (node (node (node (lf 9740205138888510980100) (lf 100064887046198) (lf 738675004505620506) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 6715425585324827770924) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 131948912394298) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640414) (lf 137999044444186) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 9731940489) (lf 117657073041494) (lf 8781505956480817807402) (lf 9731940489)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 8855401035659521736776) (lf 16577716439) (lf 16577716439)) (node (lf 3162407) (lf 138001460543550) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768341) (lf 8486313005409049673752) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 8486529193584326639668) (lf 12416639157) (lf 12416639157)) (node (lf 6778560549) (lf 1117010363385856086) (lf 6778560549) (lf 6778560549)) (node (lf 3424599) (lf 855758700689211400) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 6715389547731715719196) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 131957436039342) (lf 1130480481410842632) (lf 131957436039342) (lf 131957436039342)) (node (lf 83571944194072) (lf 6272586620770541846548) (lf 83571944194072) (lf 83571944194072)))))) (node (node (node (node (node (lf 286725) (lf 83572212711448) (lf 6125039689778361270292) (lf 286725)) (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1035927978309894198) (lf 15235326147) (lf 15235326147)) (node (lf 7584210993) (lf 1130493675550572552) (lf 7584210993) (lf 7584210993))) (node (node (lf 13490069641) (lf 100064887128118) (lf 101165405093914) (lf 13490069641)) (node (lf 15503646887) (lf 810742499382820908) (lf 15503646887) (lf 15503646887)) (node (lf 12248998395249496195084) (lf 136347898544186) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17249018097) (lf 1130514567479771162) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027071633) (lf 1035945571099918422) (lf 130854232637488) (lf 14027071633)) (node (lf 62126769446957) (lf 1035922480751755308) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761433) (lf 1080973869248626760) (lf 1761433) (lf 1761433)) (node (lf 3326247) (lf 1130517868833275972) (lf 3326247) (lf 3326247))) (node (node (lf 1261025489527685128) (lf 819738701508034584) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639129) (lf 1080962874132480052) (lf 12416639129) (lf 12416639129)) (node (lf 129757741858980) (lf 1080981565830070358) (lf 129757741858980) (lf 129757741858980)) (node (lf 3277151) (lf 909801896486158344) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 85771235967004) (lf 936849887495585812) (lf 1138823)) (node (lf 105563922071704) (lf 85768349892636) (lf 105563922071704) (lf 105563922071704)) (node (lf 1026930679425286276) (lf 1116998268757737530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056439) (lf 1130494775330652172) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 7114014731) (lf 936849888300892192) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1035922479140782124) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 1116998268757835840) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 1130494776941264932) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 125351037239303) (lf 999913478834339920) (lf 14161240211)) (node (lf 12282388627) (lf 864790088797077556) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1035937873914544200) (lf 745501) (lf 745501)) (node (lf 3473717) (lf 6051162634893771505672) (lf 3473717) (lf 3473717))) (node (node (lf 101715631349897) (lf 8486367048604578218008) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414162721943142426) (lf 7379562420672666271798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846502) (lf 1080989262411497562) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 666609715362562060) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 94567329153068) (lf 828753600967917590) (lf 2483134469)) (node (lf 1351717) (lf 8855337961075482624028) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 117653784674362) (lf 5436416071) (lf 5436416071)) (node (lf 8523800679) (lf 1130496974890811412) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 1116998269764829248) (lf 999900283352629284) (lf 253963)) (node (lf 26941055082509) (lf 94564443062316) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422773448) (lf 1080969471202164800) (lf 131955422773448) (lf 131955422773448)) (node (lf 3244303) (lf 1130517866820010022) (lf 3244303) (lf 3244303))) (node (node (lf 10268876933) (lf 126452897923174) (lf 10268876933) (lf 10268876933)) (node (lf 846776247694688404) (lf 7896107282434980642868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825364418639) (lf 131948912263244) (lf 69825364418639) (lf 69825364418639)) (node (lf 3350935) (lf 7674521149379438624776) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1080947480969445400) (lf 1286173) (lf 1286173)) (node (lf 69823216705567) (lf 9150485880549023481910) (lf 69823216705567) (lf 69823216705567)) (node (lf 1621357445350457416) (lf 1080990361923141728) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3219847) (lf 693631313126834188) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 98965107228724) (lf 855766397270605846) (lf 188423)) (node (lf 15369281669) (lf 1035913683048071196) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 131948912312378) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130745) (lf 1130507970141470742) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 9328869452) (lf 101166478655530) (lf 1187857)) (node (lf 3154468903) (lf 1080958476085837868) (lf 3154468903) (lf 3154468903)) (node (lf 1728661) (lf 963880277192048712) (lf 1728661) (lf 1728661)) (node (lf 3195163) (lf 138002265882672) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546404981246148614) (lf 8486204919017992585240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 8486466143189543338036) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 1117019159478976588) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7674593206973476683784) (lf 3195211) (lf 3195211))) (node (node (lf 846764701413179532) (lf 8486529178191163850776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 100062672404534) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438324303) (lf 9150666049822886068324) (lf 69826438324303) (lf 69826438324303)) (node (lf 702645114081869848) (lf 936849886958714892) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 155659) (lf 83572212875288) (lf 720657308937617428) (lf 155659)) (node (lf 53328528744465) (lf 810733703289798684) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 141303419363537) (lf 138001058430984) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 106507) (lf 100064618856502) (lf 747685502295261216) (lf 106507)) (node (lf 11208532105) (lf 819749696624312364) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 900825485033406528) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 1130493677161185312) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 117656804900950) (lf 936853188446388286) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 9150666019036560490540) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1646745) (lf 109958277103688) (lf 1646745) (lf 1646745)) (node (lf 3260715) (lf 138002668585030) (lf 3260715) (lf 3260715))) (node (node (lf 10268893333) (lf 864774695634288664) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184565) (lf 1116991672091082804) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 1026938371241181270) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 8191291192222633558024) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 94561892663303) (lf 6272586621870053474326) (lf 1204363)) (node (lf 2617548835) (lf 864776896402423836) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1026930672914726970) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 1130507969470382092) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136196747268) (lf 136348770959418) (lf 8191237162221244547104) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 864785692495446060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 8412679173491640680512) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211529) (lf 1130507971080994852) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 126450683084811) (lf 7674728344649111994430) (lf 29139004497941)) (node (lf 169328347856916) (lf 1026919677798334516) (lf 169328347856916) (lf 169328347856916)) (node (lf 1567305452923486236) (lf 9150666034429723279432) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3424567) (lf 5682263782215928414216) (lf 3424567) (lf 3424567))) (node (node (lf 6789122479188201341064) (lf 900803494398197784) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058221) (lf 864791190456238134) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720846502) (lf 1080990361923141722) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391859) (lf 8781316788803793485836) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 900818890580885556) (lf 8191102048734865047574) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 85768350040092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 1080981565829988410) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 137998641971220) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 963880280480464968) (lf 101166210220070) (lf 647215)) (node (lf 103915460010125) (lf 1116987273641558060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080978823360086160) (lf 8855464081656258527296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178773) (lf 138001058709546) (lf 3178773) (lf 3178773))) (node (node (lf 12147990677) (lf 9060728938) (lf 12147990677) (lf 12147990677)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658223678075989245982) (lf 126450683084876) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522881) (lf 693629114103578632) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 8412679151501408124952) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 100062001201206) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098538) (lf 136347495776352) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 720652910891106316) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 100064618446902) (lf 999881586957139990) (lf 1237127)) (node (lf 8412526040113556504708) (lf 85770363469852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 125351439925306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056429) (lf 1130517865746268182) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 125351037075467) (lf 855785095679164458) (lf 5435957261)) (node (lf 7449468967) (lf 1035922479141093420) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 1035937872303718472) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178785) (lf 138001461477438) (lf 3178785) (lf 3178785))) (node (node (lf 118209782145171) (lf 7895981166252251250712) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 98964502954036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 131949851967564) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 855785093397463048) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 9150620972045170425880) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 1026920777310273590) (lf 141300197695649) (lf 141300197695649)) (node (lf 110620845065368920025317422) (lf 126452293779558) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83571943882776) (lf 5682272796012252938260) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 548883) (lf 85770967138332) (lf 828753600833699860) (lf 548883)) (node (lf 87046201075363972919820304) (lf 819740899189112860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940559313576148996) (lf 105558217064506) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153054011731837136) (lf 1130517864806744072) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155211) (lf 117656804573242) (lf 7674593220167616217120) (lf 1155211)) (node (lf 12349391012) (lf 8855256905078282829868) (lf 12349391012) (lf 12349391012)) (node (lf 7449731147) (lf 9150485886046581620800) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 138001058627616) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 6443188235) (lf 936856486981271620) (lf 10134659219)) (node (lf 3959857203) (lf 7084369478396991160372) (lf 3959857203) (lf 3959857203)) (node (lf 6376087635) (lf 8486529204579442917448) (lf 6376087635) (lf 6376087635)) (node (lf 3211569) (lf 1130525565817438282) (lf 3211569) (lf 3211569))) (node (node (lf 101715094462601) (lf 83569326637080) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 963870381587251254) (lf 16711688377) (lf 16711688377)) (node (lf 61029808365639) (lf 9150666042126304673878) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457383) (lf 5903624713299868942348) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 94564040146951) (lf 720658406972850198) (lf 1597603)) (node (lf 11208532131) (lf 864776897476165660) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 109959619084346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 1130517865075179532) (lf 1859763) (lf 1859763))) (node (node (lf 702640716170477700) (lf 105562176585792) (lf 828753601907441700) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 900814489514475564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1026926274868363328) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 1130534359360454692) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 136348502524000) (lf 8191291221909447508030) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 864790089602433076) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690001999) (lf 117654187327564) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359035) (lf 7674512142180183867400) (lf 3359035) (lf 3359035))) (node (node (lf 50031738740763) (lf 8855337958876459368472) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 9150449851752004452406) (lf 35738356244535) (lf 35738356244535)) (node (lf 8121098343) (lf 8456585306) (lf 8121098343) (lf 8121098343)) (node (lf 3375481) (lf 828744804203675660) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 98965106982964) (lf 8191120063133374562326) (lf 10000375941)) (node (lf 99517413499043) (lf 1080949679992700956) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 126450683035706) (lf 14027399365) (lf 14027399365)) (node (lf 16712130743) (lf 1130534358286712852) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 101166210400294) (lf 1433745)) (node (lf 1062944631225090188) (lf 8412679162496524402732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151171) (lf 9150620994035402981440) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 1130514568553513002) (lf 3211543) (lf 3211543))) (node (node (lf 47830433718291) (lf 136348502573176) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503480342) (lf 98962489573428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967029966) (lf 8456503372) (lf 14967029966) (lf 14967029966)) (node (lf 3162439) (lf 7010483398720960593928) (lf 3162439) (lf 3162439))) (node (node (lf 88521223397517) (lf 83569326899224) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819284142) (lf 100064014467126) (lf 12819284142) (lf 12819284142)) (node (lf 15906676909) (lf 136347898544224) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 765688905688498188) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40133852274697) (lf 100062001020935) (lf 7010483408616565243930) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 9150620974244193681436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263322349706) (lf 126450951569466) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941693) (lf 1130493676758532122) (lf 1941693) (lf 1941693))) (node (node (lf 3288604689) (lf 136348502523980) (lf 999900283755282474) (lf 3288604689)) (node (lf 16040452267) (lf 8486529189186280128556) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 109959619117128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326241) (lf 138003608961118) (lf 3326241) (lf 3326241))) (node (node (lf 963870386017198214) (lf 9150359763266782461976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 1080962874132398132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1035953273856082082) (lf 1035945568885227606) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260753) (lf 936849886690279432) (lf 3260753) (lf 3260753))) (node (node (lf 4228112407) (lf 83571340296216) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231151776) (lf 1116992771199860790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132507192058031) (lf 1117024657037197418) (lf 132507192058031) (lf 132507192058031)) (node (lf 83571944030232) (lf 828744804740546580) (lf 83571944030232) (lf 83571944030232))))) (node (node (node (node (lf 1138821) (lf 963856091493089308) (lf 855765297221992468) (lf 1138821)) (node (lf 106113677893777) (lf 900805692213379100) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 1026926274868150330) (lf 15369576645) (lf 15369576645)) (node (lf 974899) (lf 1130485979237498892) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 9328918586) (lf 87965628235808) (lf 1155085)) (node (lf 12349374600) (lf 94563100737580) (lf 12349374600) (lf 12349374600)) (node (lf 14027448523) (lf 105559559340096) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 1130514567882424352) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 131950724382810) (lf 114361557975110) (lf 10403111059)) (node (lf 12282405043) (lf 819754094670823476) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905947) (lf 1026930674659786824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326257) (lf 1130534363252768862) (lf 3326257) (lf 3326257))) (node (node (lf 101715631349909) (lf 83571339903000) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576050203) (lf 1035927976698921014) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563297027211302) (lf 7114326106) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391851) (lf 666609713886167052) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 94567328989228) (lf 8191075027137100775446) (lf 1409359877)) (node (lf 11476983971) (lf 7896107269240841109532) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 126450682921018) (lf 1646665) (lf 1646665)) (node (lf 8523817079) (lf 1130488178797658132) (lf 8523817079) (lf 8523817079))) (node (node (lf 139271) (lf 1035933476472012864) (lf 765702101304426532) (lf 139271)) (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 1116998268757950528) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293453) (lf 1130507971215212582) (lf 3293453) (lf 3293453))) (node (node (lf 12147925139) (lf 9329164384) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 8486367063997741006900) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701855) (lf 6443188300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522875) (lf 6272568599774962565128) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 83568924131352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 8412616117599299239990) (lf 69823350956087) (lf 69823350956087)) (node (lf 7584129097) (lf 1080989262411497568) (lf 7584129097) (lf 7584129097)) (node (lf 3473785) (lf 6272586616372495335436) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 98965107064884) (lf 101165136658454) (lf 13221666949)) (node (lf 11611185285) (lf 8855401011470265925660) (lf 11611185285) (lf 11611185285)) (node (lf 114362699776136) (lf 8456454202) (lf 114362699776136) (lf 114362699776136)) (node (lf 1117028512710705334) (lf 1130494776001740822) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 109960223506504) (lf 1071957877524906022) (lf 1433735)) (node (lf 3288719403) (lf 94564443177004) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 105561572851776) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 16845832240) (lf 3326231) (lf 3326231))) (node (node (lf 47832446984211) (lf 702645109854011416) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 1080962874132234292) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332689952801) (lf 1117018059967332428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 6272631650169745866760) (lf 3293511) (lf 3293511))) (node (node (lf 720662262378037388) (lf 1035911484024815640) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 963870384271835190) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826572574827) (lf 1035953267077333092) (lf 69826572574827) (lf 69826572574827)) (node (lf 9060483083) (lf 7453250294686092181516) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 9740205143286557491204) (lf 1026920779927552054) (lf 6272640667264605274138) (lf 9740205143286557491204)) (node (lf 12282290339) (lf 7379508371979579588652) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 136347495776314) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640382) (lf 138001058578458) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805715085) (lf 117656804655190) (lf 104465953177648) (lf 10805715085)) (node (lf 1071961176664260774) (lf 1026915281496997932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14967038103) (lf 963880279876485192) (lf 14967038103) (lf 14967038103)) (node (lf 3211559) (lf 1130514569895690302) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 819738698957897752) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 1026919679543509044) (lf 101717107974297) (lf 101717107974297)) (node (lf 1603336999258325028) (lf 117656200626262) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 7674701293364533772296) (lf 3490135) (lf 3490135))) (node (node (lf 18144022470681) (lf 774704901707366428) (lf 18144022470681) (lf 18144022470681)) (node (lf 4765294659) (lf 1026920779055136822) (lf 4765294659) (lf 4765294659)) (node (lf 1080995317645164718) (lf 1130484879457419272) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83572212629528) (lf 693635709696950292) (lf 83572212629528) (lf 83572212629528)))))))
set_option maxRecDepth 524288 in
private def p37031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc1618e3b00b2025c16f914b1d4a47b41498e1b085a071c05a8acf03820d2c1ae835b1d1a39cc7658113046a47c28ffc11301a21b0c36286c70d221a5434c86ef0dce1b6410a81bb0a660592216c2df01260f5c1e9835d06b60f647398ecb030208d4216514b818e47bc76e809301ae036c16e82f91d963bb411a82c105863adc71d8059016a071c8a583d107b20fa475291fd0526386a8fec42d02f6060c0c08e571ce647de08b8170885b03dc8f6806904261bbc37986910d321b0c37e86b101a209dc040842d1e25452e06b80db23de3b740638eed05823adc1618e3b00b202d417c8ecb046a0b741a5835d1ce60a4c70d91f51d4a075c0ed914aa3eb01a413a86fd0d221ab407991ed23e206040028078a3e301a40c0816323b709d48e5c6db0f4e1c0a8a5ce8d022607c40348e570526386c0bf803f01e62bae0b1807915d31b54572c7c50d5920de37886118f8e1b42063c83707a2472c3088aeb106e0f4c17c83d1018e47bc76e86330c4e0ed4739837523fa0e243248ae90cfe452c8a3483787b247bc76e861115462b941548837018e024c8ff80e31dda47748ed8f1d1d4a456c78f8b0523ca03b40798e3b1c362116027916c8c232114308514f9d4a2a1e1f48ef88c230f448e591ef1dba47c41e982f907a22c3455580c70c222b2431986271ce60dd48fe838906fa13545898a870c86451c18b914f0f6e1f343d64845a3de3b748f883d923de3b745558b0d0552211404980c71dda477478e915b1e3e2c1490391e4a3df026c8f751f1a3e20f648fb80c7012647d478f920905ba0be47658eed00d2480a904c3d907ae0d2c1b48ecb00d208d417382750dfa1a4438a8eed240e0c228fac09323ee031c58291f507ae0d2c1b48ecb00d208d417382750e021a6436380d1240f039c77680ed01e638ec70d8097240b013c05c51f581b6038c8f391f4a3e347c48fbc0c71ce647dc78f920507a6038c17a85591dba13b48fed1fd23a7042c08991d2a40b47dc78f8e7300ce031c1ec91ff05ba0bd47768edd0126480e8ee9201a2b63c728b7c09d22dd47fe1eb83831df147f603383d107a60d2c16e82f902d23b2c8fdc6dd046a09d48fcc69f0e0947de29a85410a6218c4313850115a947d6746852108e63c623cfc7c90f3d47ce38280d10d3e1b2a8f8d1cb07a147be17a82b8818f47b475280c71d1a07c47398ef923af0d741f483d0818f47b475280c7018202640e081d5038e075c72b8e3b008a029c35d86950e2e032c06091d707a60f641848eeca3db07a40f58e8d1ce647ae04c91e68193032c06491e9846a09d28ebc0db01c647a2420d1cb1ce5184630883d1159e475c06d80e305ba0be417a8ecb1dda3b740348093108247a68ec81f903ea39cc74691e7823e0712420c3d923ba3c748ad8f1f160a479407680f31c76386c42080b8a3cb0c248f1c0d123c31c548efc7c50d85477607d83090e2a1a4436180d1091a3c4a8edc0f706121c5434886c301a22c148ecc5551e3d475e30883d6a3ab100c2c251d1838e07240e58e571c762c2e02b80b4960b12647894ae781be0f5a567c0d707ad18463088acd8cda189c565c3890cd52afe06b8abd87f60f4a420c66f0c5e014c02a858a8c2319bc336862f0b0a2b3c5828abf1082184422b8471156e2af478c846315692afe337862f0b0a189c2db85a51595210655f884116122b9c20d91d115992b2e55d883d16022b8c20d91d115952c162dd85c30cde19b48ea861316052b3e317866f0b0a2b3c56091d516092b3e4218ae91616106c5674b05960a19bc33685b90c262c3a8eac62f0c4e0a1c2d351d3a39a3a32567cacf23a311d42318f18a39f09948c551cd813207128e5c35d1df1472617e83d2a38f19bc33683cd0e6b184c30d84a30c011aa63548734a33b467439b51c584e20d428e1d1a90d571aac3e551c181120a720b6c16d06e946fe31f8680a32f465c39b51bd862e46ee331832f23731ee48dbc7c90e451aae35587b70cc546d618f8342a36704ac19751b18d0e19aa8d7c63f0cc546b611e8038a3571aac3a451a98c961a028d3c21107bd4696355874907bd468e1ef835323431d24395c7cd0e551c9610d814303c11a9639283df0d4a1d328cfc7cb233b1f34390519b862a0cba8ccc15d06a52b26576852915911ec63d886248dc7049431d46a78d4e1b8a8cbc7cd0f6d4656352872f06a51dee3e6877aa3271ef43924577806600d42bb51918ca2463e0ae84f6856b0bd415a44d185e60ada263c4c701b213428c6c64b077e0d428c5c38b23130ea41a05187822e054a8c1d183230b46142d885bd1acd46166b685b31ac9460e6af8d5d0b6e35628c0cc3d188a16f4621517f861645f637e917b8f8a1c528bcc0d9044945de0368103033a022a8bac75d22e71e9c36d517181ba038401c423d847608f431d516f894a11da8b6c06d020e06a48b5c45d011545a625480e4a2cf040c0c88224a2cb040c03681a908b6022a8b1d15b22bd45863e28770a2bf38542908e18a2bb09942c64471813a100c238515b894215528acc06d020a11640454471893e11c28abc3b30cf145561d68678a2a70bdc15c5151847e0ad23c9c7c90f25453e2b38624a29b19fc8a5c7b722931f343e551478c86198a8a2c6450cc5450e26e84df0071450618d83b7074144fe11f82f3051544f625a84b91aa9) (ReplayFast.packedGroup 6 0x49864238ebb004e2c4492f8ecd046a025c92e925305de01a4319862f0c4e0f4c1eb83830696031c0c4837504ea03948f587011cfa1a6436380d103ea3bac25285af1dca3b9c2ce85cb18ee06dc6d6525f812e0bd415c82cb07a60f5c1c18296a4bb02440498e7d1d9a473417a925980660af292ad25305de01a406886c70d321c04928834b07ae0bd4766823524ad4946034827523d208b476682f50579487e1a5925107a1479e04b91e7243e486e8fa8e949623009c92988471d760bbc03492091c5647bc0478ecd1622495492c80d107ae038c90d8e6303f2496e2aa8eeaa43708d4177806923d639f477281f50b3a3bac13b915b24363ba28f3c1e903d639f48f38e62a4b308d417780690d8e1a6438092578b2609da92acb1107a238ac0758e9524a30fa476f524980aa022a588c847004e49247748ebb241247bc766823505de01a41a582750e021a6436386ff0d2a1d9c715808f24a618cc3138b1101a2039c0758e9524a20dd41c383830455494e24d8ee4a4a347ac73e806f241247bc7668e2b011e456c0838eeb093a03440748e0d249649441e680e5003e45b2928c191249f041c115524b893a127c7738ee50b961004290846e96232c448f58e7d03ea456c77552499d7648248f78ecd046a0bbc034834b04ea1c0434c86c71c56023c077849101a22c448f58e7d03ea3bac90dc08f09221bfc34a87670aaa12947738ee50b9611f4200846c962318cc31383751cc60e1c1c181eb07a63a54584c0d70455211e01382f924364824925884707a60f5c1c18369050e3b7c336867107f60f6406082eb012601c471682c3107a0c2438a87170d221a5438486bb1612456c083923301ca10b40ea849f038e029c0038045055e172c7284b098cde19b430b8607157b2c0c5888b08908f009c925921b24120be40388abd23e20f4c1eb8369050e3b7c71683d9058649342448491093a20f407281070aaa3c6a41ec847107e178c41e4b118bc62c4255ec2f90ce219b455e82f92491493604982c301da48aa925d21b241247bc17c8ecf24930d6c1eb52478216044c8e68e7aa48b01e40028162a45b03ec248922c861b0c340685243814e0c24920c6bb247f1f1c38b523d813a487624f80e4a437486c146921ca46b48d40684ce38f6a1b6266acce319b6178c66a523b8cde19b430952398db248de3da86c6a46b1b24911d17302c5487617c81892436025c8fe8071004e19c433683d307ae03941ec83fb06d247d491182bf243948b60688609061b1b2c186871d8d3e1c7290ec4890cde19b491680c10196487490f83090e2a1a443d1923322b6129430b923503e239bc73686090b9631f40db8db4a46b3a247438e850c12172c2c885eea46748c474581f91cb148c60f881f51ce148b69168edea45f002421b522da44e122491580f30cde19b414782871c06384c9128613093e458c30385911b5d48ae17291e500ce48a60358e6aa44f02440498e7aa44b03ec0798e16a4470164910c0970171486e17c809723fa01c401386710cde19b416a83d307ae0f641ad836903120fec07291f524363b3c7328edf1cfe0bac0f880910912025c03391e501e64814707521f9cfa07c4731521d9cf607c4730521b9dbe486690c8eac9617025c0ed8b0aa4330b0476752178f8a1b528ffc06723fd485603c80d123bf477c356520f89e605a2905c7a70dd50626338866d01fe2af2013c6710cde009c90580970312474c17c82d523fb08fc15e51d383123adc765822f00d2009c15f86710cde474c06080cb1dda0b5417a83d707a647b61a583d92425474e77681891d6e3b2c117920b012e009c15f86710cde0b5417a82bd00664734746809123a6453c07b8ea523e23be28e9c2f52416025c15e802b23da1224072514f85c201a406891e50d8e0f6434c83d10e020d2c13a4ae5a3d20f641a583d08313482c0c481c700b247b4543c097016d210657286fc8313453c0bd920b10823a948fa8e8d150e0d2c90a8e1b00ca009c77682cb1dba0b7c0c486910daa1bf48f48ecb06d239cc8e9819f83e2058a0c4d14f02f62a1c90580271dda485470d80f300ca210475282cb1dba0b7c15f86330c4e1ab438a807903120c2401f83d91cae0f4c0cf82f906e9453e543834b2416009c77692151c3603cc03288411d4a0b2c76e82df23da453c1e9822305f2076c7658e5723d200fc37e86910d5a01e477c817f06ba39ca8a7c841229d47d60eb842c950f21047528a8707a10626032817b031201e401f8e569083210490a8e1a9083482c01382cb1dba483c17c8ecb046a037c77682df012621041e883d923f9210690580271dda0b2c76e823505be0d2c8fa8840a42b0a4c77c5213861245f413a52118f8a1bf2907c1fd0ce219b41eb83d307060fea906c7c70dcd482e01392098ce219bc16c82db01360bd490351ed804e19c433780d301ae47b416c82db240f08e415e51ed804e035c1e98eed07b22b3c06c80d3057e19c4336810101fe03f42398f1d1d4a0fec70d8f1923da0d6c03280951d960b848ee52038f8a1d5a8e8c6e722971f1c3624027804e3be2573c6ef04292afe338866d157d10b604c81c0818f18cc313806f00e20dd45734027a3de3b740638027005201b406a80df239a386c8f88e8d1d4a47442168eec818f452c8f880c71dd947c61f483d2818f47bc76e80c70582)) (q (ReplayFast.packedGroup 6 0x2f4013866f0cda2b8c5538b01160e47dc15585cb0bce185c080921f1d8a3a1c0db81b5229e281c079924922c520f648d8093108e49bc313862f0b5e47ac01380bd05ca19c49048ed303c6459c93982c301da29cc071883ca4e7024c7138e211c462c4407b81e923e520f641e8ae3154e2c0450385cb036a11cc7434f07813a11ca769c69b017a009c7838ed322cf124424e849b1e1e456c7884f07a3d6039c07980ed1bfa49248b34ed3a412246c049884724de189c31785af23d6009c05e82e51e0e035c06c8a73058615547694f07a412246c34d88470c4e18bc2d791eb017a009c337866d1e0e185c93991f7058638cc7108e370c12112453a92491bf947de5808b070bbe2af2783c09324de47ac172915b1da60b0c8fb8a729da7024c7138e211c724a2c5884a7385ca2b8c5538b01160e177c936491b908e49bc313862f0b5e47ac01380bd05ca3c1c9428eb91cf63b54705849b01e64a1c714803d24d211242228ed91da611c476b8a73020e456c8fb928d1db6148448d4a739c5239ec913867103c63a4c0e5929b14e6118c53151f7a3d601bc3388195045608941e691f703c94a6e0f481cb01a202a494bc6c30f8a1ae2943d2971e0e211c9428e0b1daa025c9438449088a3b6476981012533016c05c5297817a3c1c42392851c1603cc0138ed509363ae434d926f05ca482404b928708923b64080928d2523038c264528581360bd415c928524113c1e34d806f0ce219b4783809b05ea0ae415e83d307ae4824011835d01fa022c0c883fa9e0f1a6c42386270c5e16bc8f58027017a19bc3368e7b1e0e041492486070c2629d293ec097009e02d293ccc7b0bbe31da53acdaf18f206d453a524980de19c48eb808b0322062c0f051d78ce2013c02881e49e0f009c76a849b23d6489c34d884724de189c31785af00de02f4172866f0cda185c76c80fb0c1236bc63c8d2324da110406b8ed30332492234dc84724de189c31785af23d6009c05e82e50ce219bc336843f0d3648248f792271e0e38a475c8e7b1daa03b424d92691c16117430b8ed90c1236bc63c81b524da29d493e91d703c549a601e922f00fa09dc35680190d221d5c21b4f07a3d61a6c90491ef244e10fc42386270c5e16bc01380bd25223c1c93c9269252b0274949c49f08e53c1e07980ed1bfa020c7835291a4e603ec0768e368d3710fc42386270c5e16bc8f580bd004e1a6c9429227250e4a449129272a52349a490fc49f243d49a6172928f24d203cc7018e1522c6172c6d6528f892e126c7865269a4de49a47618e851e1a2c442e5870118ee36b434c81b7251149a69478b110e0a48bc34f8e150ebe49a2947ce791d8a172c2008c771b5a10dc0db86a18ec2034435086cca45f1bf438286910d3e1ab43af922ea50f211c942809724de189c31785af23d6009c05e82e51d723b54705849b01e64a1c080928d01c6487c76b8401086e1d5c3af86910d3e1ab4382807d000e09da946d1eb1cf6489c03783d701ca0d2c25082791db64a2e38081f50d324a2636380d0a50f19bc336861725054a1604b82f505720f5c165835d05294a0e91282e5244e39ec76a8ed91c16126c3048daf18f206dc940c0d10d861b1c34886990d5a1d6c917d22f00f91a6e21f884724de189c31785af23d6009c05e82e50cde19b434d927908ba185c30389431bd636bc63c8df30bce116c93682f51cf63b5476981b707fe034421b86c724ff1ed43ad527d85ea3b3a936d1eb07a60f5c1ec834b061e1c5434886c30dfa034413c926ca4f70b2c15c5279887e117493952778e0a1e243af5273812649bc313862f0b5e0b94337866d0c2e49ac9398b110dfa1c0434886990e2a1b1c93a86091e1e3a2478d849b03ea034293acdeb18f20a9c185527381260b947638e791d92124430481f524e337ac63c80d1054e1b2c38e830aa4df01a40358ec2a4d7024c172926b092218246f58daf18f20a9c18587150d221b0c37e80d1162249b60db8e78a4d73b1c7878b11093649aa34dc847004e1a6c05e526b8e0a1a7c3af8437087610042768f1524cf12942ac469b81f602fc027809705ca3c1c34d845d1db23b1c17a925f84ee492e11682bca3cf3a8c8eb8ef69e0f03dc05f82e50d362c4474891d71d792c4611a82768d3703ec07b80c5017e1c1434f875f0d363a748eb8ef08d3710fc21b83ff08ba3a848b28f06817b211c0138ebb00d20bbc9298b1123ce02f4073869b00de497c766823524ce013c9258ee901f23a540c8808b087e164c13b87050d3e1d7c772843707fe45947715269880210da925c04f046a47ac73e82ef24d21bfc38286950d3e492c3af8eeb0942494c034921f1dce15642768ee50b3a100421e526985de01a492b52679c1a03c474a91d70539492e04b870b0ece492c90f8ee70b960abc931c2bf0171487e04b84728d37479c07380c11622009c4238ebb05de01a4731925f1d9a08d49318e0d01e23a548fa921f1cfa09d408987030d361b6c0b1817b02fe3b7c72483e924cb076c1115263908e2c4492f91e701ce3b7c02780970ce219bc92dc29324b549861538c78a4bb19c433686330c4e0dd41fd83d0a4b70b5405c5255880213cc21e51e79622025c4238ebb004e497492f8ecd24c2038c92d91e724a9496e11a82ef00d2495c8f58e7d24a60bbc03487010d321b1c06881f524b5) (q (ReplayFast.packedGroup 6 0x189c05e82fd25360f5c1e9924706e94afe18d83c507454af607f8b0aa37f06040bf8e4123ea38723e5c7cd0f9646fa95dc6d10f8e1aba95cce7b0b963a1a55fc103157d457e8af8e028a8b122425384a3095215148f280fb1e363c542908e888a8b06dc2a28e8aa56f186c2fe52ad817a0bf41eb91ef24ae4a9c05e82fd06960f4c1ec92af255a039c07680fb256a03742519225240a38da95ac62f0c4e4ace2d58600a563128c07252af85be0b8475c52ada4de0c2438c87b50e024aac8f48ebca55749bc75c8ed50b2a09e2954c4a90aa94a9e05e82fd23920f5c923c287238f471c2fd520f80ce3b6c76a924703f2483a946cf071e1949ce24c8ec2a4e30d741eb526982324732721ce4302fa3972926c06f249949762fd86010c0612241865257817a0bf494d524d86ba05c2915c31724d1488e91180690d921c0c06885eb04f5281e503928d1c51453e04d82f505720af415f822d229d47de1ec830ea2cf01a48f4916704f13aa641e91e89cd31ed43804deb9cc2391c7058b8782fe058a55ec0f301da37f2503c2c705863aa2391c6f30d471ed4358469f80d22e1a34dc5cb1d891a660c082128d23126c76142ab80ce034491c8168817b211c013862f0c4e02f417282ab0d461a6c7628e5f24e6027403385af1d86126c34892a91d72024c34f83d106961c8c74891f101c611dc01a91cd1cf207c408980d10d8e1a6436c8169128713b427985591d911c8e049849b00ce0b94337866d03d6184c303859124e11a7e34d88470d463b1401380bd05561a449548eb901263b0c24d86270c5e16bc9398e5f1bd619bc33683d907d23a440f5922b0c260a9c303859118f11a46761849b1cbe019c93982e50c66189c1ba925d07a249d41ec80e305ea1c8c75c924d0126389c068921f0d863b1c34886090e2a0c3a34dc2ab004e02f417288470c66189c034869b018e0dd492e83d1159e49d406d80e305ea250c23b8025006a0ff420191cd140e39ac7348e610936167458887050d3e1d7c21b843f088a38040d4808a940f489c1ec806905ca3b3c7788e7f046a126c2ce81f104ee49343808e2d0d32487c3638ef513db03ec06849438d361a8c779469b80d237ac35182ab004e02f417288470cde19b4317862725422af414986130b4e250c7368e150c0e164c4f681811d3e47c417a8ed70d36281a4a1c293048e01a417283b5254a164c92b91f704ba181c6f989431b5e31e45c185e723c60c5c0db9269865a46741d152658f9a1cda92bc59325524a941728607254201a46f9894313da1a6c2f38e0b1daa398492b817f08963a4c723926923e20fa471480d724c92af635182ab017a211c01386710cde19b431786270c26169c55e92a90c0e164c16a8ea90d3647da55ec66f053219c495392a905aa181c04e8abd05820b1c71480fd24094aa617a929ba5360f4a953c22f00d20b94338866f24da4a9c13b91f70c0e1bf416a869105ea1c5493a830b01ee3a7a953c2bf058247bc76b52a581e603b4912921f1bf94a8e17a83d2a5370e0c1eb4deb817a211c013866f0cda18bc31386130b4e4a6c3038ec30b2237aa572c0f701e6381234ac23500d20abc384870b0d221a5438a86ff15ca0c22950c395070e0f4292bc06903d6034436386990e021b0c34886ad030201e400392568d471a8c01380bd108e19bc336862f0c4e184c2d386070b2636bc6f584631ac94a7e385929da47e0c2a94dc66f0cda18bc31386130b4e181c2c98deaa51b0b04712517780a245da604cc0d1812178460046a3908e1a8c75e4b87807e01e2391c1f90aaa3b22351c027108e02f4155928d1d72172c1da929b1d220fa41e8838906fa19bc336862f0c4e184c2d386071bd631f46fb8b8719aa16cc18b83df1bc21d2c2c386a3048e1c8c196529b804e211c05e82ab251a3ae42e58e5f00ce125c04a82e50cde19b407b81eb01a21b0c34887150c26181c8f1830f05820f6475383d105260e1c704818113e54a3672f8067092e0254172809b05ea0ae415e82bf0066473473c81f124ea3a44945c0f7250f181c8f152758c66189c8f8837507ad49b6762859d1e190aae155926d24e94a163e386baa3c7478c1855275908e009c2c88ec2a4e703ec0768ec7243e389a936c0270b260aaa924c34b23d148de2c98e78a2ff025c3d251678b3a3b52571c10100b202d2553c09300d208d45888a75855e1bfc48dc7c70e1520f691b87008f4b040405c45ef80d22c42155d1eb004e02f417288470cde19b431786270b5e246c41e809705560afc16086070d36185c080921f0bde172c5398eb08bdf4a3c9378dad0bde1e9434c8701162239e428e8ec494e7016405c469ba4c237aa155c83d1236024c423926f0c4e18bc2d791eb004e02f4172866f0cda0aac73c823516221bf437f86910d2a1c5438582af0b963a1c90f86171d1203ec3049274855719bc48d82ab107a024c34d884724de189c31785af004e02f43368aa70c2e29cc571860714e93b4e2ef8db294eb025c8f582e514ea37ac6d78c791be602c492485e7244a11cc071926c95c7024c78a928f1d8a03ec3048235229e36bc0db8c78954f246c41e869b108e49bc313862f0b5e47ac01380bd05ca040490f923b14e6181c53a9249140d29ce2e5851d1b59281e7628e15162203cc8bf42ab907a246c049869b108e189c31785af23d6) (ReplayFast.packedGroup 6 0x19bc66f8e750772320462c8aa91152229c61183bf174246e473f87050e020df41c387890f6a2ccc4cd869d0e1a0ac473d82bd006e08b411c82db01fe088c0ed8e3f08ea3104098812d1d0e118400d43b999be39d40c4869500de39e473e8e81026618cc3138b2506e20e1c1dc80e704550ee6592834b00d20b8c46283bb0772254c8dc87050dfa1e243e286cb0e2a0c2c301924b12a20342925c48901ca17f40838e8d09223a228dcc0692371231603488c506121c643da8701237347a413a924b1cf5337e0c48e7900d239f474082e3026607b41ed80f71846230c66f830923ca0f1438c84890f6a1c0413c92b50bd63a3234ace791d0218cc3138e5906f20d345928ba083134a6c1e98133248e39f49538e7905c201a49569209012e02f494d83d924ae031c0c483d701ca0d2c25384a31d0e3a2404a80fb0d2a0c2473d8719057a1ed4116870104e946ae14682d4976b2c341e28a94964b2c941db83c519bd2c9660683bb17691cd61ee91ab0e6d0c761df8ba0826704cc64086330c5e189c337831d164a47ac95087351dc246e461183bf17420de41be828d16663aac2c3824b18dd46e615f87a51d9a47ac7318ee1254219c4336838307ee2e8496a834d051a3aea39ad2a1057e1e94338866d0e6a308c1c1839707160fdc5d08c7f16660c548fa8a07048e4b32451d1b906591cd695091eb190218cc313866d0cde0c1c63e88a3077e2e841bc828705061cd2451c30506020afc3d291eb114e228c7338ed1259e0b041618ebf1d5e38bc11a8293258a0acc7088e4d0e1a4b1c0bf87b50d6201e2950d1eb190219c431986270cda0fcc1b98c2317420efc7774b259cfe39f4099831d1d0222a415f8b2501ae4a8473b82c1058e39ec71082bb004602e2950c133063a3a0473e8b2511520afc14682931c0603cc95d8e7901c63a0473e82e3114e228c6408e7b05fe08d4159870d0e161ed43e387010e2e47a458883bf0b1e471e18786030bf12c961718133114e22a44518c81057e0ae473d82c1259239dc701828d01e639e411a82b30e1a1c2c3da87c70e021c5c8f48b11077e163c2c9830f1d1a1b3e30185fa863b0afc8f7929b248e39ec73f92a123e249c4964899b1cea39640c08e02826718cc313813325360c7436791eb164a0dd41e98287238e02f2367c31d1cfd0e7632485390d010c7692b8133873a3b84099839d1d0247ac73382bf0f4a3b44151831d0e6e1f3439082c1058638bc9628e4d021a1b3c5a0c317065904ce1ce831d0e6e1f3439082bf06960c6c5a08b250f4a3b440998ebf1dde4b3e14692cf1d5d04ce1a58b25057e1e947688133259f0b0477052c39e0e3bfa960ceff092e3c123d2c0990f4904ce7778099057e3abc19682931c223b840998e2f05863b4495dc239057504ce07992c723d6399c9628e4d021a05fc34f92bb02652d061a5839d1d022c9694d83d6873b4b4c1ce47a5857600cc8e6439d873a0ed418e87370f9a1c8433886330c4e19b459292c107762d043d291eb06e60fcc5da52c1873a0ed496191eb0f492d06317866f25820e0c1be8b41065a091c2c392daa58318bc3378bb525820cb412392ce964b0e741da86330c4e2c9218ec6330c4e0c741da839d074e0c6c592c3170f4a47ac96183bb25ae2c9414692c106f22ed2592d1eb013219c4319862706e62c941a1811903894b5e319862725ae4b048c5837316494b5e338863316822ed41be83408f4b0afc73d809b05760ae4011823901ae39dc73e82c7017238821cec2bf05460e7496c92d707764b7473f92c9051a380c73c8e7d00ca03cc8f482c30dfa38843e2809700b21c54187860b0f4a3a2296ece771cfe18bc337858725b62ed45fd824b25814b6e1c1837d1682092c66652d78c5e19bc60692db1cee4b741be92d6a5bb19c4319862f0cde0d0496b52db9cfe254c15f83831cfa337c16183db1c424b6c73a52d9873a0ed415f86710cda0f141db895319be4b6473e83f70586388496dc0ff14e54b66319862f0cde39dc8c592d79716092c2c38de4873b0e74969c3c525a54b5615091f5140e38ac1628eaaa5a736dc2918dd0a5a3091c1cb838b1bf22e2c966c32d25971ca43a88cd38f8645121ced1eb073a0ed4319862725860eec6698247259a0a341bc8bb525820e5c605832d0c7e4b2a966d1eb0c66189c9664cd3a3d618cc3138cd3259b0dcc5f3852317e5334e3198cd306fa462c5da4cd3a3d64b0c317866f19a62c945da8397181618fc96692cf8496161c5fd52cd865a4b2e39487510f86198a669c6330c5e189c337837907060e241438cdd0b0e334c2d98ccca58718cc31786270cde30341b9837907120a341438df90b0e37bc1d2c5b31bc90c761d183a5063a0c6c18b82a30d9f4b0c36792471c0639fc964c2931cfa0b0473b46cf857e3a0470891eb1cce4b2471780fd24fa4b140eb8e4d1d3205f48f58e6701fa49f40eb8e9903d64b14726806702c61b5436d87c50f4e1b3c381813323d2012c75f828f1d5d4b0e9618e81013247ac73392cd1d3207148fa81191c5e3934074817f25954b368f58e6701e20604965d2c700ca01e435787c70da204cc71792c985863b82099c099258a393409981c703814b1604c92c4a58f026401e803f1c5e3934962c11903b2070a961d29b248e0f4c73f92c187060e2c592529b85fa02f2923d1eb0c66)))) (q (q (ReplayFast.packedGroup 6 0x4bd2980cf1f09e639ca6bfc6310c4e14047688e611db63b74279867b1afd4bfe71c921f1e354bf676d8e291db2148490f8ed6a5f739cc7828113073e06fa366c6cd01a14be68bd8ed105d63c12384d22725f2317c0df81130e114be65f3839f1cc23b6c33d84f30a9d4bde06892f58d861f14356807ca5e73a4c0e48e46a5e311240bf807aa5df05fc0b252ed80ca06040b252eb89e639b295cc13125723a32974ce351c761484973c5cb08dd45ee174917aa5cb010c222807c961b157c58652e38d461dd2970c2e9073e005c00c81bf08d20aca96fc44b2503019494052dd8a3a316296dc4f3055522160c08884a51f4a3c78984931e314b6636180d0a5af0f6c1cf8a9aa5ab46e41718ed0a5a703448f186c30f8a1c548b08ed105823aba968d1e101a14b3e9138e7b259b08d48f952c989323a12962c0d107b647868f0830ea5774aec17782f11d7d4aee76582ed1e094a9e7688ed70cf614846d952a18b3a2c428f9d1f304ed3a7624d8e9ca53b053c27547af8f921ebc3124bed97da4a5e1db83bf18bd2eb65d68cc1078a306a760cec109d23912903c065240d4a2e1cf83caa50f1a8c38c524b81e249160328080a45b13b42a95207808201e28fec18101e20b8457551df8b1e18028e8c065242946e617482df1dc146ae01e803f1c4e4b1472251a580ca010c228807aa2f70bc476e516187b60c3a8a5c55f09812bae032914b0f121c1413a8015000e2baa8a5c0650d6a1b749224b05893a2c1241ec83d04f12fb65f683bb173138fe24a80d099bf3b841a68e6298ff006c068914b0d251c4636582ad0f121c42620ceab1d9a026c9034be797ce3a32606c0e3099d302e03784ff02e52f9e1cf8edc976b045c92647618e8e1d825c5d29701a12cce36280d0964b0e7c06891d103712c3606884c122c21b0a559cecd073e3b82553c09b0e6d29d63bf83e28e471c8c10949f798060f146f9499b8c5e189c2d5495382fe392a4a8c6a30d79253e04982ac918b1a5406848c38bea18bc31385a49153473408c81e6914f0eec1ee48a58f9e1ce63e48738910b019407881eb0426058c67186f2907f1e9c38741c18ce202640e091cd0232079c04f91eb237e38f40c18e5a8f771de43a386c08eff11843a64737847e0bcc15e469d8f121a72384ce710cf639ca370c0d123be01ea34ac7a70d9115168d2873688c31ef43dd43c38d9603421dcce8123d6399a1d2ce6523d639fa158c77f0f221f520c4c17d065d04ce18b832e826304cc0c4813123d60ac473383b91d3207ac0338ee1074a19c40e281c1006600a401a811903ce118476883c30a8a3c1434a8489092e11dc77f469585be024c94545459d32399c31386310a8a128c2548f011e063bf4280855f09e636122a2c66d0cde03942fe81010c350f0e7708ed105be024c07b83a501c611dc77f83c305f63afc55382350b1e0abc2fc870b0c064a721e1cee11da20b7c04980f707863c12230d1eb1cce07ac07b8067057a038c16e82f708e63c1477f80950787125c94343b9874a0ac48f58e6700ce3b840e281c123ea00cc01a8119038e38bc726808f01da011405386bb0d721f1c3e286c50e2e1c241dc82bd01c60b7417b847706163c1477f8609092e3c04068915b03f23c0a1dcce2f011e3b8476882df055e08d41188ebf1d5e0a34777431d9dc219c433683d907ee07140e091f5006604640e38e2f1c9a023c0768045014e1aec3e3871706120b7416f82bd1da10ac68f583a50ce218bc313866d0cde0c741e182b107720fcc1fb8397071607148fa803305b20b6c15e828d04c20bdc2d384610a8a2e2c606831725a1151623083c518162fec2d98c0088c331fc63785b318ed0f0e1d286710c66189c337837906e60a0c8fe828d07060b5434a431d874a19c431986270cde0f6434a831d06f20dcc14191fd235504c60c48e8108c204c418ec3d9164a0c746404131826606247408461056239f417186710cda19bc1dc83f3026239ec913854505aa39e414982351c060abc079870922f60c22098c66d0ce20624740846107720fdc0fe83f3072a0e2c0988e7d05c604cc15082f305ee39e47468069107e22144a88b8b13ee303418b83c3069a0e9c91687371d121f348ad86e11d1612748f280f3030d221617183c5078e19ec4428e8b245a220e8ad8e8888c304c406b8e7d03123a0417181330c66189c1a582831cf20dc40348383070e118417b8e8d045639d40f683db01ee230c8f2849b1d0920fe7468e7d0cda19bc640867b1d16456c74486170e1b182463e469595522c341dd8ab288c301a473d9227046a29d48f44131831204cc23081311cf1118674083a50ce219b48fe854508c22aa458683bb15660e0c1f944618ce219bc23045459d0219c433782b108c30b541468e7e87732c9461142b1976a2aa2098c133074a0624338866d04e204c41ec83f307060e5c1ca82b0874b19c4337809b012e0b6441f42b180d239f40c48e8105c604cc15883a5110630344428be723721bf43e287150612039c07d80e51d1215148ad8e8d0cf63a2a1d2c2b11cfa062474082e3026619c433783c5069a2c344a78df91cb205c401982bd1cf60b54553826107490ac673e81891d020b8c09986710cde2aa44528ba118fe0d3472c817100660af473d82d5154e09842d98c6e826339e40348e7d03123a0417181330ce2) (ReplayFast.packedGroup 6 0x3c6a9c3c5cb1e193c2664080911e3e3b6c7848f1725cf10049735385886a005c20081691cd94e0e62f8c530a72311a9c0c1f31df94dfe0df800500f94df60f981f51e054dee64092f3073e14e462f51e78d8e1ed43ad86c50f8e1b9c992932723ce3bfa41ec83d01a14de62448f07251d4dde33d85911b654dd61cf92e1037a14b423553738eb24dc63e38766a6db0194224936ca6df019406886c30f8a1ab403e800723e5153e33d854ea6db10d421d83fd080249ac9368f18a6b700d423a52f380ca1b1436387c70f6a1b9c3ad91e708694b9607086330c4e4b940bc817303360dc2972c1f301c6037404880330216045c15e81bf03760e7c97951e783e632040488017080206fc1cf92e49903479c9ad8c80a6d706d43f353578cda19bc9ab536981a248e40b253678cda19bc95bc2fd256d32068f38c810aa94d9606886c30d8e1f143da86ad0eb601ec004843488e711cc77f52b38c5e189c16e92b2a6ab034436186c70f8a1ed4356875b26aa10d29b1d15b1e014cbe1b483d6a4d7027423b40c7818e0392640d32f23ce12a464080bd1df9320699791e70952128464080bd1e01320699791e70952129464088470a3a3bfa640d1e709521284336866f0c2e4cbc013936305d611242528489012206c4032862f0c4e16bc93585cb245a03440db8c791902178463e526b80ca3b9c936926aa45b1b1c3da875b08920194200922ca6c7479c254932f26c62a9c4238ed0a6c7479c25484a10cda19bc30b8449265e009c252848901c603740d8862f0c4e16bc94182b9057e4d240db8c790b3a321475d4c79a4f231e29a4d35f012201949a48ee726c318248f1535f85ca0bbc75d528380ca01cc7668eb90b3a4a0a9a6c03d080211f405486bd0f6a1d6c9a6535d89423c3a997d1e7265e4d6e07a80f326b14cf678a8f1d0b964cf29acd15b1dd14cf63178627267a3b1a997d1e7268a4cba9abc2fb256d4d4622784bca65f479c9a0932ea6970f6c611534189121552997d32f26954c2e032930aa50307cc0489280a65f479c2aa932f05d24d4428e91e709423c54224809103e6019406886c70f6a1d6c36187c50d5a4d040329355801201f2966d26d25994d46997839f23ce19b4337935526a23c6425482fb0bfa4c6430d5355a65e0ba404881f300ca034436387b50e024d4476293538b2a2c429a8d32f05d202440f9806501a21b1c3da875b0d8a1f1c38586e723ce4b849a68555269f12842548f1ca69b0194224922da45a10d2997d1e7265e4d1604e933f894a11ca997d1e725524a3c99782f103e6479c048806501a21b1c3da875b267e2a9c76b8ed50aaa2a9c2508ed90b224c9299fd32f23ce4d1499f934b8a3a3c3299fc09b05e202440f9806501a21b1c3da87010eb61b0c3e286ad26923b14936827704f208b400c800706960d3415e843d00f239b406f84ed267d4d26048806501a210049a48ec101c61552760c09b0d8a1f1c34986c30f8a1ab40488065057a08b411c8ea70082006c03e810f088a3b029a4c4010136019406886c70f6a1d6c2ce843d09da156407182bd268f08b48f9534585e202440f9806501a21b1c3da875b1dae3ae476a80650802167421e932509da3b6499cc4a10ab14cbe8f392a91e324a3c76e809b0e6e0ed495d81f30122019406886c30d8e1f143da86ad0eb64804789527b89da0aaa900c40124f61124900527b8136019421a807d09da00f402085591c763adc071927aa6570d3457553038926123476b93091e294bfe17182ed1d75497e0328ec31daa026c17b925ea5cb3b5c9849302a503044c1a682aaa3cf4cbc28d932b1e224b949408f091e064bfc91881e923cd4bfe78f933905d6126c0488065046a4a4e2ce91f29e134a0404881f3073e3c22940c0e901ea4bfa784cf1f05d63c24788849b013a3bac9408c8525263c6a642c66d0cde12b43048617190a4d0e2f18c7ca6831644993533f82f605da972d32f0a363c7c9958f11093602740488edb0e6e3b24177859d26824b9478181f3267d4d0628d80f31dd54cfe78492811e213c26788844508923c242388f1aa67b16bc63bc59d18ed4ce64238ec8a5cb019404d873705ea47bc76482bd07ae0f4c15f82ef045a0d2c1ec82750dfa1f1438a83091dd517c699c86090be2027403284491e0a17749724f05813a3c12972c4c10a664b92782cf05264d4cee1a583d6a6730194224809d0a824b9621a8f0587fa11d2013c0271e093c2e0328f1325ca3c2a99bc03d01554cd62768176a667064c115533180ca47a2997d30526554cb6079849325bd4cae28d851d1e2d4ca6187917d23d14c96245806508024c92993c065264b112421b5323a3d21bf491793218f8a163c38a93110bf54a6615f9298a63f03cc0748e2aa63b03cc24c859525bd4c6e3b884bea633128c98793192636039403892b4a6373b9c338866f26354c3e04d82bd00564c3a98dc0971c6a0b641618832a6333b9c76b83b50ce219b4337810702023a7c1fb93179c6a0b6496bc2c325ad4c3e338866f01360ae415e80e504724c3a98ac43500f64c4e276817b02e54c46301830ea61f040416d530d81360bdc15e8037094e11da985c58f23e54c0e0328ed71e2a026c39b82f701ea4c0a984c4a3260f18bc313809b0e6e0bdc9595305813a129c2395303857a1124762823905da3ac497ac0d10082)) (q (ReplayFast.packedGroup 6 0x12a47618f1105c207d48a780d11d523b52239c081095a320404880651dca11cc553935725aa12a4253937d1e1a3bf476a80d10d8a1f1c373870b0ece4b8423d846a88e702049c080811dca11cc04880650d1e3afc98382e11da208d498586010bf2036c06b860323c60afc16182c11c5e29cc757468f895a19b4337861b012201940408ee505c6034436287c70dce11cc64085f90d1e0e7c0df801526163b0a347c0811dca11cc2fe82f708a61ac2239cc810122019406e80e309524df47618efd05da034436186c70f8a1ed438a870108e6163c2fd860323c60c3c15f8bed05720d2c8f48ed488e73b0c0328b1124bd02062568c810c5e189c336866f0d1e185c040884723a616bc91892011d761674154ced31b5902061548e670d1e020455392f9190212b4336866f0c2e35e4154809100ca034436287c70ece48b40138ed10c124b9c48f8472a45b1a3c0408aa725f2024403280d10d8a1f1c37386c30f8a1ab464084ad0cda19bc30b8d7905521124928839f2459494676e86091b7219ec2aa8eda810312b4336866f0d1e185c1548c81012201943178627257616bc04080d103e6009c9188ee08103189c31785af257612b4336866f0c2e112436186c70f8a1ed4356875b0e024db4276855923ce48c4980806f010148c63049200810313b40328ecb260201f4040800702f609d41a58176a3cf189c31785af1dc23aec7768eeb0cf616746d9468f855212b4336866f256e12b415493570d1e399e2aa937c8d1f0aa4224809100ca1a3c8dc80d10d861b1436387c50f8e1ed435686e70eb61c04916839f1d7e4dbc8f4807d0102163c1a5800902f6180421a80df09da05740bb8e66a3bf024403291b901a21b1c3da875b0d8a1f1c37386c30f8a1ab41508c81156622640df810b002e0014089843500f64c4c731468f8d1e477c97f82e11d7d477e34782a90892024403280d10d624c3417b91df23cd1ac6048806501a21b1c3da87010d8a1f1c37386c30f8a1c543568c811d723b449b7807d0b1e001400385f9037e09d430183b7061d1a3e7708ecd261a0bdc9c642a9895a3204336866f0d1e2a9c15488470c2e35e435881f326fa009c76884a50c123bfc2e58db48d6332043478aa70552211c256866d0cde185c6bc92f90892024403280d10d861b1436387c50f8e1ed435687710dce1d6c358922d073e009c30484c10a5212fa916cc81012201949bf4d7995663bb462c8c5f0d9f177c62d46b1895a19b433786171da23b3476e86091b7236d433d85e31db64c942528ed685531a3c07184a905524df499792308553129c254868f154e038c2248c8100ca189c31886b107a60f5c1ec834b06b60da42808be70d9e0b7c9078d790552311a367c4490122019406886c70f6a1d6c36c9385241e3bdc36792eaa41f3bac2798e6297cf3b6c76b8e610802483c27986df0ec210d2358c4a701c612b404880650cda19bc35891b926f51ac6253868f154e038c256809100ca19b43378ed11d9a0b8c9bd468f889212b4640862f0c4e19b4337868f0c2e16bc58586b103e6009c900860917ce3b82900cdb91b6a178c6d74be780ca3aec928859d245d1ac634780bd0d1e2c2c35882a10122019406886270c5e16bc256866d0cde185c224920117ce3b2475f8ecb094a0e7c916926d18f148061508b0b19022f9c75f938f1d952f9e048806501a21b143e386e70d861f143568c8103624dbc03e859d000a009c5f381be98833b849c78eec96174aec9af91d28d63038c06e81b1095a112434786b105720af415f80370122019406886c30d8e1f143da86ad0eb611d4255934924023c62358c6270c5e16bc336866f0c2e4a0c76e468f81c6112403284a90d1e032c0fa937d1d923bac1e983d707b20d2c35893231db51ac607180dd057a0ae411682bf24251a3e25480e30122019458583d706961a3c7648eeb05c2034475492f48d1f1a3c15086b10eaf4abc1738eba8d631a3c0718b0b07ae0d2c1e983d9094e1124048806501a21b1c3da875b0e021ac436793311d891b3e048806501a21b1c3da875b0d8a1f1c3b3844919021004992846f086a163c276925d054e4e0a358c0e300ca3b9c20084351dbe13cc9388e628d1f038c58583d307b2129c06e84490122019494c82bd057200cc1168239057e4bd434782e11d8a3a9c020807d0d5a1ac43e287b50eae1c6499283110b1e1b3a347c0e301c202440328ee718821004020807d0d5a1f143ab868f086a006c27684f3021e398c724818f02e54bd607180dd08920f4c1ec929905720afc03280d10d8e1ed438091e524a3038c1eb834b01ba494475d529980ca3b3475c82e101a24dbc99086c2961712a4224809116163b2478182ed0b2a4dba585c4a701c60374224809100ca4a6458582bd04724e3475f8ee11d5e0b8497a538d895a0244032866d0cde4bfc9bdc0d123ce4bce2c792e58c3617ea94cc4a701b2038c06e8449012201948dc80d10d86479c3e2858f0ee217ec30184c1097e4dec77f8ee108fa11e48f18e2f25323bea585c4a701b2038c640809100ca3b347688eb905c603449b786c30d8a4bcc2c787c50f8e13b427985fb0d5a1c543738e610c0601f418592e5007a00fc15f8e291616391a946c489091a122c946535da6ba3b549c68efd1e224e3e1cf867b18bd4e36789938b89463c3a9c4c4a90946) (q (ReplayFast.packedGroup 6 0xf5c1a583d307b20204048806523d21c1437e87890f8a1b2c38a80d1061e07d430193890bf91a3e15482fd07ae0d2c48f808100ca153c25193051da61a3c1b485551daa112c5f3468f923e020415482fd0a9e128c95a454f87ae0d2c1e983d900ca3b6404d873723de0af476382bf045a0b8490942a9923e0204640809100ca474c1548aa725aa034436287c70dce1c2c347854f0e123bf49ae92d523a602441cf8c59113606fc0de86cf002a043c0e382ad057e0b0c1608f07270e2b8a384c54f0d1e02048e9809100ca247c1548aa725aa034436287c70ece32043848f01004e4b9c94a8efe8e13153c347808123a60244032891f05522a9c96a80d10d8e1ed43ad86c50f8e1d9c38586e719020e7c62c8c5f113606fc0de8017002a043c0e382ad057e0b0c16086cf0e122b8c9c785e31e1210f46bcc4ed0ab12b8e72b8e3b1d6e01746bc470999020e7c44d8c5f01220364250849f1e124ba433d80b51cae017475b46cf98be3164336866f0c2e1b3c78e454f85522a9c767854f1da91ac633d86130c0e36e22a7c6b105522a9c0408ed91da21a3c76e91d30122019448f92d501a21b243d387870d8a1f1c3b386e700e232040d886710cda2b8c5f68bad07ee456c3848f0903264cd42a74ae3954e02441a583611afe39842ac811324f51ac61548aa701023b64768868f1dba474c0488065123e4b5406886c90f4e1e1c36287c70ece3204250849f1e123b5c33d840108d614a42a6468f8102474c0488065123e0aa455392d501a21b143e3870b0dce0bec34786b11e02128c300858f25be3bf2358c2fb00e202046408091073e226c0df81bd002a043c0e382ad057e0b0c16086b109464c1430080e52632163c080932d1c651ac67298e371d664d5c02e80d901691a3e17d8aa71db2128c300858f25be3b52154c08123a6247c04880650d624aec06886c30d8a1b1c3e287c70f6a1ab438a86e70e020aa45718efd19020204150935d25760e7c62c8f070d1e1a6e34d8eca8d1f02048e9809119020e7c0df80050216226462f806523d22c4403c834b0d1e05ec0b892fa95c70aa45718efc98af18bc31385a695c70aa476182a90102474c04880650d624aec06886c30f8a1c5448f8c810cda19bc62b8ae31e261a3c6db85dd0c2636e2347c5e30bc21a3c62c4c5785523b52571c09b01a21b0c3e28715107a47cc1a5822d17da0aec15f8308855302048e9809100ca1ac495d80d10d8e1ed438086c50f8e1c2c37386c30f8a1ab448f8c8115c60aa462b839f1d7e4a840134c578c4e18bc2d78c810122316462f889b037e06f462b8015021e071c2f182ad1cae3c2c15f82c300be38ec6bcc10101690aa631386b10c5e16bc95d808123a6247c640809100ca0aa475f8ed1004e026c2ce8dad23e636cc11685df05760afc8f142a9990202043588ae30c4e18bc2d791d30122019495d80d105523b2c75c8d790aaa4ddc7644d7981c6127c76084011d890aa664080810d62189c31785af23a6024403292bb01a21b1c3da87010d861f1438a891f1af23a9c04d82a90c06478c18782bf17da0aec1a5822d04e90aa6313862f0b5e32041548091123e155498e8f1e9d4f3b748b3859d18ae0f146d94d79990202043588ae30c4e18bc2d791d30122019495d80d10d8a1f1c3b3891f01ba038c250849f1d4e0af46bc82b89d4f3b74784859d254d2b8e313862f0b5e19b43378ec70c2e3c74154c59d055236ba358c08123a63a9c35891b91d523bf4048806501a21b143e3870b0dce02049c5891f19020e7c62f889b037e06f400a81c7055a0afc16182c115c6019406886c70f6a1c0436187c50e2a47a498583bf238d3aa604091d30122019435891b901a21b1c3da87010d861f1438a8ea72716247c6408ec71e0208d48f4930b069617e45f693108d6302048e98ea727161ac49838ed08d633aa404091d31d4e4e2c48f8c8101220194319862705c6034436187c50e2a4c1c358843f1de2180c187916107b22fb4749837906e2041c9994ef181024e2c77851d383e64d8c9be4ea7a3a6477c8dc891f1902024403280d10d8a1f1c373870b23ce3afc1cf889b037e06f400a81c7055a0afc16182c115c7389c5718ea6a3cf1b1c3da870100ca4d4a8efd1b9010202440328ec71e0208d40f9859523e5474e48f8ea909464c249598ed103e6112c3584ef18bfa035c2654ea9923e02047638ed91e020bb404d82f7057a0ae40f98d79845a0afc6bc491f923e3aa405e4ed385ea4c3a754c91f01023ba417e84a30c020f5c31786270b560d6c76f491f923e3b92733c5a71b65247e77081f30122019448f8eed05e2034436287c70ece02047748c811cce2a9c7668c4122b63c22733cee922b6479a48fcee103e6247c5538ee51d9a112c8ef491f9dc207cc048806525fe034436287c70dce3b9477081f301023ba4640809126123b3455991df037e11140878ee309d23922040d28d010111ce1cf834d1731020623980bd01011a3e1dd830e81031a3c040891f1dfa2a9c256866d0cde11cc30b808119023c4c76a8609073e316a48fc68f095a19b433784730c2e0204640891e9af3024403280d10d8e1ed43808c8123ca4a5c13a4a738c1219ec6dc491f8c5e189c78985af24611a3e0408ee488e70204256847305fa0f5c347835b1de11a3e772936705fa0f5c1a5809100ca) (ReplayFast.packedGroup 6 0x18241e38df28553167404a80771cfa03cc96f408180ee020415486db00e24d5c17d8e85013210b40e280e50232471a36dc0811e26020415486e1013247ac216869b038a00a408c8e4f05ee042c97f806523be156427691d31d72397c7228ec5012605fc0b286d50db61f143d386ad0d920344245915b1ca5477e04082a90dc202648f5842d0d36071401481191c9e0bdc97f806523a63ae48d58e5f1c8a3b24049817f24e648528e9c2a90dc202648f5869b038a046497f8aea9c9f19b433785fd01ca471c30d4aeb9cd62bac72751c78ce2474a154c0810ce20aa404c842d038a00a408c91c726ae0bec07291d3820e04040f351c781020aa48f58f130d3602640e2811925fe4ad417b80c723733b147368e5115d70d340bf8aea9e2701dc2aa81bc8d3703c4079921b263d031e2008493012a4bfc04c81c50232042c8f5806501a21b0c36286c70f8a1f1c3da86ad0d261b6438080c70d36250e72f8e4512864bba34dc099038a046408591eb00ca08d400d803f1c7a0d348f440c78132071408c91eb1c8e39840638eb88553020403b8e7d1d0e0b8c04a82a926ae0bec300858f265a456c0de42a980ee39f42aa80771cf2025417181bd263a3a2a040c07700ca03740718489094612a415481bd010247ac0e2803302320af48b3869b1e1a39ac7278095007e05fc90a469b81c6037404081c500660af48b3811923d601dc25481bd09463c4c2c7869aa2cf46e496a8ecc8d371a6c76c8f151dd2024c9964f138cda19bc9724f11855201947238e611db200fc9784e5385523b1c7378e53018f05fc34f408180ee12a40de84a30552122406c80e301ba019473e8e871d123a2c74282e3012a031c04084490802034423c847d0b1e1b0c3638e831c4217ec3e287b500b602e430187710eb60afc8a5843524ba39d427983d91cb208ac0cd8e7e9e1701947398edd1d9607dc1a691fb1bd53c2604c81c50232042c8f580770262019404a84970b963ae47238e6102fe0d340b186db0f4e1b2406880f101d23a4c8fa8e289de301dc0de8099038a046408591eb00ca3b7478f8deb01262c1436d87a70d923bc40684f058132071408591eb00ee06f473993011d960d341558ef181e203a462b4ed380ee4ae2760c09305553ace73088851d253aa607180dd00ee04c4250934f094a3a2478a81c50b9600cc15e8ed8932b189c31785af1db62f9c4ca4d7f891201dc09880651afe024c06886c70f6a1b646f585cb1d8a39b45c38e509bd701947398e57170e3b2a6bfc48901c6037403280730a9e3ae47308095069a034491c8dea8dc301dc742469b889203d424480e301ba0194040854f1cda3944049803f02fe1b82255c0e301ba071401982bd0232042c8f58077026218cc31383790956129434d8c8183ee39cc7368c418b96398234dd17b01ea122403b813100ca31045f3809301a21b1c3da86d90d3601942ce8e731cae2e1e1a68b869883189c31785af01ea122407180dd00ca020478c8ec50a9e39b4728823501263102255c0dd038a00d425684750955315e75291f51c7531061a6817f2446301a5f3cedd0b3a3ae24cacedd1d72398433d834d180d252603b8e8d1cf21674313862f0b5e0bc407a84ad091201940de84ab1d1619ec4a480d10d8e1ed43ad8f04913313cc977473785da3ae2376c03f0d9f05fc03c46a1a4061ab22a7c0771d0e3b5c92c81c4837b07dc0fd8e7123d63a2a063c0950892019404080d10b1e1b0c2fd87c50c064c6a040c065012a1a8499240778102039c07880f301ea01dc98f8e951dd2025c05e82fd094647c40634077810203d40798c8100ee06f49ac8c411dd50f8e3a8874f07c506f6640808101e603d403b931f26b23b847768ecd012e3bac39b867b1d7606f42c98db2837b02040798077263e025c766873718ad01de04080f31dca153c251808101e6039c98f8097190203d43678ee1073e226407282fb1d76487c77380c50182024403286710cda10040de8bad17320fcc66f839502ee26540b884ed00ee042c21a81bf241a1d620dec54f0946020407a80f30d9e3b841cf8c8101ce4c7c04b889901ca0bec75d80f11d2a0304061809100ca18cc313834b06f20dc48f48383032606f4382454f81020aa607a80f31dd1020637680bd0dda0aa4244808105fa0f4c1eb86010bfa0f641a586030a9e2f9c9828287019e456c6bf8ea724e63b22753c065265135fe77384951dd52f9e15486ed09124d9a2a7c4890d9e1c242a793051dae12548ad8eda923f0f6c60d46ed9afe456c376891f1e211bb61548489123e3c1c15484951e1906f63c482230dda071c0de491f9afe2f9c48f82a90912124c96182a90932124c640839f26820a84338866f1e2e487c16c8e391c670b0c5514d7f81023c3c15480810926126478a93451e352f9e5f38ee4975b2fb45d64be78552124c24c8ee7268a3baa48fc91f17cd317e1ed8bac98b30e1c1b84be7a6f20aa2571d2531dd9247e15487091daa126498193451db51c2624493068d9f3ba4766868f85ee4c3a154c2a90d1e02f22a7ced905ea153a347c2a9123e020417e83d70d1e0b7c36787090946180414382a905fa02041eb891f0d1e0b7c3678709094617f430183d307b20244032915b1d9207d4968470986960244763836926ae39bc9c59389022607c496d46cf923e1a3c16f82a905fa))))) (q (q (q (ReplayFast.packedGroup 6 0x32417482e71d7d032639b8ed081030ab400a8235037e3b142908ec880ef032403b84ab010103260409247010201dc17c83d706d22a9c0e092330d9e3b4a063c4a926ad01de0408077013a031c8f581c5006a11dc07184a507a60f5c93a83d906960322063c0c700ef01dc04080bd010247ac17e83d307ae49d41ec834b019212a48ad9366819302640e2810b085a071c8f581c1019222140fc8ea28193396c0f78e7080ef070406080cb010201dc0328e791cfa032404d91ef05ea0af415f83d307ae08b48f640c980ee3a1c0e080c1019602047698e7b05fa0f4c1eb83d906963a9c06486030e0a17f42fd87890946163c3af8e89264a3a120e0c081074a1a6c0e084aba60a211a0e0c3a5013a12ac0e2803508ee038c24484a716160702255c3a5018f020403b8e791cfa0b8406380bc874b1a6c04084ab154e0e9492380771cf60b7c73e43a5810212ac17c83d706b60f4c03880650ce219b436a8099085a0714934810b07f6087c0728489074a034404980950a9d0e9604082f907ae0d6c1a580650d8e1ed436c83a512a6058a1d2c08105f20f5c1ad807707491b5604084ab05f20f5c1ad80771cfd12ae255869b8d3603cc03b8e7c8957020425582dd07a60f5c1ec834b0daa02648f5842d038a49d40e3803302160af43ab8eb28dab01dc73c82e11cf912ae04080bd0daa12242558099038a00a4216808124d20bf407291c726cd1b5604084ab2536070604c81c5021600cc21681c723d6020403283d307ae49d415e83d906960704759809301a21b0c36387c50f6a1bbc36c821302c6396a255c0771cfa3a1c73c84ab0be3125424588831d1512ae03b8e87012a020403280d1229e1b1c7698e7b0f6a0bf4380924907ad020603b80811d0202640e28035095611d477f44ab80ee02041dc8e810132071408c8e4d02fe1a6c9638131012a12ac75f8aa71da2459c2e580270be247440fc8f030d9f12a48ad93568be3124c77e44ab812a01dc04083b91d0202640e281191c9a05fc21681c70d364b1c34f86af0f8e1aec25581f903d63c0c74c936323ea38bc23e80a889570204770807707723a0404c81c5023239340bf869b0d3e1ab43e286d50d860b8404a810b00ca03440b28489092a13b42ac8f02810301dc040809d095601c45539167260a17c499f81bc8be3027403b85f10db63a122f8c09d0d9e17c436dd35b03891b2e30484be8be301dc0328e7d1cb2489c74680f30936034436186c70d961f143da87890ee21d6c3d485f124d60ff42018e83088a10d427684f30ab23a2a367c07700ca47ac73e92271d1a03cc24d80d10d861b1c36587c50f6a1e2435687710eb61ea42f8926b006a0ff42018e830086111498a45f180ee3a3424d8e7d01e619b4337849f094a3a2430b8e8b0be229ca255c08100ee12ac0de84a51e2512ae97f8081013a01dc2558ee51d0a3b0c07991eb038a046457544ab81024bfc063809d0c66189c31886cf23d607141bc803508ee12ac24f84a51cde3b1c78e8f1b0a020d3433d84f317bd1b3e97f80c700ee01947468e7d1cf248dc24d80f30d9e49ac2018e83088a4dbc917801104ed1b3e03b849f094a252474440c780ee0194253930d24d600d420191cd1d0639f47428e791cf6010c22280f300fa1ab43e286fd26a5020603b813101021b3c5538ed323d632040638f0d01021b3c5538ed30132071408c869b23d645ec03280950db64a3c06846db80ee04c4553894300ca1b0c3e286ad0db6172c3768e468db71b0c3e286ad00ca1bb472b46cf818e1b848f586cf03ee39aa367c081018e4aec3708099038a046434d91eb2372020495d80c70dc202648f5869b038a00cc08581190db618cc313837911321b3c24a849723b11b3e3d280950132071408c810b0d3647ac03280d10d861b1c3e287b50d5a1b646f58995170e46ac72f86cf1c892e1e04a806501a21b1c3da87010d861f1438a86b9057e01dc098830b23ca17745f691f304f2118c003822f069a02ac72e82cb1c3d26560328e631c922e1c75d48998132071408c810b23d63c2478540c7810201dc09880c7154e3b4c8f5869b055232047698099038a04648f5917b251e019444c89951dae39b47288093007e05fc06886c30f8a1ab403d84491d5215524cac55522f6019404a80d10d861f1437786ad00ee04c48f589430132071408c842d038e12847548f11269a172c8df8c5712130f6c10948999da602640e28119021647ac947807702620194484809501a21b1c3da86d9128622642e5930125de395a44cc0651c8e226476d4943988239ca484c0651dae39b47288f17012605fc279936885533b9c76685cb1dd9031e040807725760aa406381bd1e2612ac75440c781024aec1548099038a0464085803323d61a6c36d855501024aec154809923d61a6c0e280330216046436d928f00ca242406886c70f6a1b644a1808125760aa48f589090132071408586330c4e0de434d928f018e26543d282bf1afd242631886270a0218bc2d780951e3239b478b926d09e624226bfc6270c5e16bc0328f0523ca478c2ce9279076e20f24cacee719be398c90780950555031e154809923d61a6c0e280330216046436d928f00ca031c4ca8ef101264b3236dc0e3057a35fa154c6270c5e16bc94780770cda19bc7468e7d1d0e39e42ce82a9037a456c30b8e8918f2) (ReplayFast.packedGroup 6 0x185c93785af0e120e7c2a789530d8a1f1c373870b0e6e005428e81be8e6f0acc2e58ea507b6182c61247099dba3a4c76c83db0957182466a42ad817219b433883f70dda078c156839f0cde0b6428e89ec855b4bfc75c8e931c5201a41ed81cb118a148c51741c180ee386c7058e050b960e7c9a54081817219b433883f70dda070439b891f073e12ac04082ac8957247c39b92ff108e12ac76446ed85522acc96e40b98ce219bc05c809b05ee0ae415e802b04720b6c37680ff01ca0e96251862f0c4e19b4337861b07491bb605c82f701360ae415f92ff03e602443768ec51dce3a7c03483db01ee1c248f246ed817219bc338809b05ee0ae415e823905b608b401582bf25fe07cc04880770e121bb425480e501fa1d5c70646ed8cda19c41fb92ff03e60244376875701fa0394251926f0ece3b1c74887431d911d9e04881f325fe1d9c36387b50e0219b433792f304ed1d5e03b8e091c0a2b9403483db23c91bb603b8e0d1d2a3bac07e852101ca128c774855f196a314c1dd8da4855b3b242908994838319b433883f71d7202043ab40b9a5fe07cc04880770ce219bc0e08e151d8a3b5c0348235073e1bb415680b905aa0a4c7794741834e3bca387c1030455150e07d848f01a10ab676b8ee70ce219bc16c8e35058603b455182ad15561c2c3e386c501a2150c78b915b1e2a123478646ed9dae0e7c77386710cda0fdc74f83db25521ae660d8c291e2e14d460e44739dae3b9c338866f262d07063768a1122b61ae450e8711108a041c8ad92ff03e6024403b8e0908e6457c70c8069046a250c24a81c103261f1c37f87410e1e49245d6470f80de025c1cf81f301220f64945834b02e2008408581bf0dd61e9c387926305591c461cf92ff03e60244338866f05b228844a482c301da2a8c4178aa90a42119c76480d1046a1c42510c07722be38cc6fe4a1d873e041c8ad80770ce219bc7068eeb0a42250c44d829305aa3aac55182c5240a38aa35cc10722b64bfc0f980770ce219bc7058ecd1d723b6c03484950a42250c35c8097009e496a35cc0771c16069c08380911c5203b406886c30d8a1f143e386b90dce08940768091038e06ec1498005140e029a508c6710cda0fdc50e8eb91d763a441cf8a10943b1bb42518555010128461ed8c231836118c60b48c583e602447668e291d26072c07683db042e28dc51786f508ce231204fc6c901a10206034866d0ce20fdc97f81f301221cdc48f809f073e28444ca85211d460f6c07b8c2308ce034436287c70dce1c2c04082c11d6a0a4c77b4995809e19b433883f70c6618bc313866f12862eb460d837907b6065c8ac82930b163a6c4ca8e8e9423013c319862f0c4e19bc775852112862eb41bc819722b20a4c771858b1d5626562be8c54813f027c336867107ee12b497f81f301223b347498edb25fa03dc62f849501a20d2c36387b50e024aaa48fc6710cde0b640f1891f073e26544f685211d464b5c71c49ed98362a8c1ed82c31c45265674a8e2b1dd6072c2908a24923f3b347148e931db6072c1ed8521145d1cde03b8e0b1c1a38148af839f123d1bb6338866f0dda1cdc75c839f132a27b405c82d505263af24f6cebb1d723b1c338866f05b2389c23e82c3153d226644c8ec8932b1cdc75c839f1d7619c433683f71d220f6c60d852125523b2239bc6ed0e6e4aa44414953891627b205cc04f012e040c05c488380d24bfc0f9888312a60e7c11a88991e36122c4ca48999106013c04b81030ce219bc44c49958206024477580fb01a21b143e386e70e160ab415f927d257a071c72a810f0371254e0278097020619c43378edb1133148492d8942910719c433782d911060e7c4a488991dd23c6c161852115452526338866f05b238ac71c85211546281c14989438ce218cc313866d06e20fcc5d6489988fa2a7c61c82c30a423baa441c6710cde0b6431986271d9a38a476d8ed90a4211f45628c391a96281c1e2829306e22f3239bc6ed25fe19c433683f70e6e4aa4423c06903e602443ab839f046a1d9c36287c70e160ab43d4c2bf0eb51d9e3b38ee91d423c6c07b8e3e8ecf122c06880fb01f23a523adc04f01fa48823abcecd1d263b6c76c874387b614842af8cb48e6f19b433883f70c66189c0f187430952156427f83790e6d1d0e338866f05b21d0c1cf87570a42289461c8c5318362a8c052820b1c451d0e7668e291d263b6c76c847d07b6157c64f46eda5fe07cc04880771c12385c7058e0d00d203ec245839f046a034436286c90f8e1e9c373870b0e860ab415f82c3058237f4703809700b21bb495e80ff1bfe02d408781c703711bb61cf81f300ee381437683db09521564945834d09fe3802255c521271e12aa39bc67103c61d6c1cf869b0ece0d347638e910e6e389a3b3ce5b1cde1cdc70f475b9db23a4c75c8e291cc211f40e5834d142d1d5e71c8ea31e361cde0e5847d14411bb603b915f1c32385c702855f18a51a6e5d0869b1731032e0658eda8dc3128407246db971602aa36aca11077e287234dc463172911ce319862706f201dc7048e011c22457c23944ab9e3e12ac78e454fa67a3c3a255c39f271e314c2af8ea488ef01dc31786271c12384470a8e1b073e172c2d78c771c250e962d585fa83831d9c38586e70a4201dc9ba8e1081973b7431786271daa16bc5f392a68193)) (q (ReplayFast.packedGroup 6 0x386c348915b0c2e07020dbc027154e01dc70582911d9d065e70882911ddd02060b58128804f19b433780271d023a1c73e92ff012a02048ad8e89091603ec9548e8d0c2e182473f8e8d1cf201a403b8e030c5e189c1498e770b4e08bc2c98df323e60f1c63c40818102009c7438095032e06dc73f807708e6380a0dbce791cfa3a2c9648e81037a01dc701806925fe19c433683d907e60a4c73b8477108a38820cbce811cf24bfc03b8e031d12065c2398e7e832f3a040de8e7d00d23a2c2a186c30f8a1c5407d83d90c160c3a040c0271cf201a474380951d024bfc73e81311cea07b41ed80f701024ae4746809b092e034436187c50e2a47948b082bf0bba4d1c15d40819d0239e42f880f703da02540cb86030c160204744419781ee07b403492c48173026c8a9408180d2128c2fe85f905ee163c96740278cda19bc04880811dfe3afc77080b9032e009c96081cd22b64d8c30b80fb036e11ec77741b7804e3afc31786270b5e3bf4918859d036e31e223dc0771c220a4c757822f05c201a42c991f2839b07340cbd2a91d7e02449be8f03092a148477780771c2218bc33781a70526065c1568efb0b164c247578ee10ce219bc76882d5058215f457042ad80aa45620cbcee100ee38441498eaf045e0b84034866d0cde3c0407d91f30b1e065c17b92e4832f3b8407d8eaf1da20b0430591e28173020477f80b90a3a065a0e6cf030a42065e0138ee10c5e189c336866f0c26169c303920081733bbc75f92a90171032e17b860081733a640f480911e06125405c84a30d1e01dc70884a31dc203dc03482e101a21b1c3da87011da2032c14992d281970b8403486030bf2163c58840b99d3207a40488ee101ee01a41708f03092a034436187c50f021484780855f039a11ec2974081812201dc0f992ff01720204065915b032e38547628ee71e323c54034849101f6182406886c30f8a1c5415687410e1d0ab68fb8ee6832f065c28e8942832f02e404080cb032e01dc15684731c110ab605c80810196456c336866f0c2e065c25582ad0d2a11cc8ad80770c66189c70b86090d3603fc99983791c020d345d183bb18211a6e03b8e171bfa11f462183bb1add1a5631786270b4e181c66a454f8d360eec5eb44ab9df201dc70d8473820612aa17fc43f0981065e336866f22b6185c97f81f3012219c4317862707b20fcc0cb8497055a0bfc2d386070c5e0a4c3378587072e0e0c2398dfb1bd216cc6f9447388e60f149a18c7888e7300c2f18c0885ff01dc70492251c2e01a4068860923c10ab6336866f22b6185c317862726b2169c302851d2401070603b8e0b1c2e0e7c2e5870c832f0f648ad80771c363bb47658f1d0526122c07d8eb7032e0b041568edc819702e40658f191e2e19ec78c8ee71d8a18bc313866d0cde0bfa065c0cb010202e42a781c108e63b2431786270cda19bc30985a70c0e164c66a8c79077637ca239c62f0c4e19b433784728d2301dc705915f271e38622a7c0771c363c7c0818521128612ae0d3822a819702e431786270cda19bc0658ec51dce3c6478b867b05ff184c2d386070b2637ca065c66d0ce20fcc04080b90c5e189c33780cb05fe12ac76484738c26169c23944ab85fe070431786270cda19bc1c186130b4e181c2c989f718f111de16380ed23c911ce290867b240236dc2ee8db285ff07041ec92ff03e6024403b862f0c4e19b43378e1b1d963c7c0d3829300d22c1429082ff1c76013c1c186130b4e161c23b834d08e639ca23bcbe517d216c45f1447380ee386c036809b02e200cc15d82bf23ba45b478e42ff9d6e03b4163819683833bb477585210cf63bb475d862f0c4e164c73340cb810201dc0e080cb1c123ae444c88450e21032e04082ff0172032c23b884511050bfe04081c101721c4406542b985822a8a0e0c0771c1a3aec7668a1d1105065e765806923c90206336867107ee02e497f81f3012202047628ee71d3e01a41ed80f7032e070478b855509121a420e0c0771c2a01b474f8f1903e602443388b050cf603446608c290d8606d43e28a3b0dde475c0f18217042603f42af817b22d63c520cbcee71d3e0f6c03b8e1500da3c64336867107ee19bc17f8ed708e60e7c04b80fd184630a435c80e50bbe128430b8c24810319b433883f701724bfc0f98091010207040cb84ab1d223a942aa80691d3a026c07184a105723a8415f80fb26c112ae97f83db0a9e1554765862f0c4e19b433784a10c2e3b1c2d784aa8a9f03dc1ed81f30122153c24b85550d2301a404d80e305720afc8f2454f87b607cc04882ad8aaa01a404d80e3269e0ae415f91dc832f19b433883f701720ab434a83db0a9e3b2c3488ec90a4222ec0cb46958cda19bc7528ea30a421ac22a7c66d0ce20fdc1ed854f0a3a32ec66085df247632f22a7c0f700d24bfc0f980911e3e2c1429080d11286317c363834b0f6a1c041498275045e3ada156c0771c3638148af8e1907b619ec66041c18cda19c41fb92ff03e6024403b8e0d1d763a545718eed00d2065c77581c10aa908b60348276838301a474a809b01c6128415e8ee91dca08b407c9292832f4bfc0f980910c66189c290867b12862eb46608379032e276c108820d0a9a034434a8786810319b433883f701724bfc0f980910c5e189c33782ff0dda02040e0806d055a025c07e80e50942) (q (ReplayFast.packedGroup 6 0x18ea3c4c1f50e111e1e02c82d124411e0e17e83d48f031cac390476781da011c16387668efb041c26447798302067a05bc057016d0dde32e837086df0dbc3168376834f069c185476fa4ee10da3b6c1f523fd1d9e04792428ecb01a48f9476380d220f23abc09526591d56170931c8ea701ac917475181ea4d423a7c48f22951d1e04a92e68e8b0bb49404743892a49520e0c1eb03810e9607183a48e8307ac976473f83d647f239bc48d264d1cbe047933680ef01dc8af407d80ca01f203cc06500f101fe032807e80f7019403d41b9812206e213ac06904e902ae04780aa855f024c15741bb812206ea0dfc091037d10e60358438886f01ac21b40a7811e029a236c09508d910d60358434887b01ac21e443b80d610ea13dc06904f509e6034827882d3019c0b4416580ce05920b3c06702cd058e033816288d7025423540a9811e02a2056c08f01590ace04982b288df025423747298f7a1ec2391c7bd0ef91c463de872e8e1b1f243b7401b8f6a006a385c7b50f311bee3da86fa8da71ed436947098f8a4b62382c7c50f451c063e287648dfb1d443a746f98ea21cfa37ac7510e511bb63c8878e8dd71eac3d046e78f561e5a372c7ab0ec51a5e3e686968db71d1c3ce46d98e8e1de2368c7470ea91b3e3c4879a8d931e9c3c346c78f4e1bd2349c7c70d251b163e387528d871f1c37c46258f66189234bc7ad0c4914be3c1852e80371a5c00d46938d26006a232c0f100ca119235fc39f03e60ba41e5419f8226019c0cf44d18136134215ac09b056902ee04b80ba88eb027423a428b80e20a2a15ec09b05790ade04d82b68d77026c8a842bb81360aea0bbc06f02ed05e60378178811701b404540b5812e02d20bac06f02e905ce0378172838702640e141bd83e606f20c6c18d17691ae602a91648d6301c489f469f80ee386a34ec0771c311a6e03b8e168d2b01dc70a469180ee384a347c0771c1917c603b8e0a8a9f01dc704454380ee3812255c0771c0111ee03b8dfc88ef01dc701447380ee384205bc1db016d11a617e92b088cf1abc3e386d1026905c6037819302e11196391807887f3045c1f8c06f02e10f1e02b8a86877303cc34f431d87560b5215cc06f032205c2154c2e301ee0f6c1844277a47e1c2a0e6c04f01fa2a1a05bc09701fe02da0d3c09724c5065e41f86ea82631e243a240d187f219d41f840c98e8e1db2057c7c50dc9009e0578ef3004e02bc777402781a2009c21681d523ea02540d886330c4e47ac0578373026219b433883f305522eb4233846301922a9c8b38e6500ce07dc0cb828f140e3ab47258e2d009603b436d4197815e3b7a068c0af1dde009c05781b7012a06c4319862723d60dcc098866d0ce20fcc5d6846701922a9c147916701a2459c76f8e9703ee019c07b83db24324792068c09523d648a415c40c9804e06c4319862723d602bc1b981310cda19c41f98196815f009c8f58077015e385477f8ee71cda0a4414992ff00ce3b14758834d045e09d438287890d7e03248fa842d1c6a071c04780ed058e011c05340c9804e02bc03b8e1505223b141498eb1045e3bfc97f91eb1cda019c1a682750dfa1f1438a86330c4e0de477381b1026219c433683f71d3e03dc1ed8b9106120a9c15f87a51dad02be0d8813123d6026433886330c4e19bc04a81cd05220a4c1bc80c701a247d408181a7085a0b6c0e381d50f4a032413b80af140e08ac1ec831d012a07dc1dc91e50912125423385551d920d3454643b98c5e19bc2c380fb01da389c71b8e25069a0ab4548857d1c6102be064866f0ce20b6c06386330c4e0de404a8ebb1c9238ac7558ecd19be012c162822f04ea2a3438284630f121afc0574277818e397c7318e5d1c3e38f4503822f01da011405386bd0d761ed43e386fb0e021c5c1278277038b16c418540d1a3d6031c0d880d107723afc74c8ee11d5e07ac07b91cd045e0b8404a81b10262042c08c8e4d009607148f9827708ca084a0e2c5951df90346336867107ee47ac319862706f202540d88131175a119c23491eb018e4bfc15c8099038a042c08c80d11d223a3c720834d045e012c13a821380361a7438240d18132071408c842d038e07dc97f91eb018e0f1c07b83db01a2479436182bf0f8a1e94377821302fa390c1608e46878f031c75d8e491d56337c11791db03810ae68f58e5b1cc639740f680f707b6479415f82c10f4a39820e6c0771c22383415482e303990aa604a842d03aa071c8fa91eb00ee38347008abd1bfa37fc171806703ee011415480a70d761f1c362895301a2385c24a915b1c310aa603b82bf05861e9470541cda3d601dc7068ae51c0238140fb83db24d237fc086817d00ee47ac7008067012a10b40e382130de61bd43da87a70db21b240b280d109da122424a85591c310706086817d02c506de03b8e0e832f2eb42318e65032e0d3475e41978a9e2ea2063c06700d2397a013c077004e031c70182911cfd031e0138077032e009c55386710cda19bc0db839f018e0a4414782d51de607048ad861b0d9e0734336866f22b6186c313862f0b4a3be477a8c8518f107361548eed26b2181463e41c1873e3b7c77b852115460b0475640c7836e0e7c0138aa700ee070406381cd051a383a0e6c0771c1a19c43378e0705aa0ae2063c07722be458c06341c180ee383470a866d0cde) (ReplayFast.packedGroup 6 0xeac04b809b1c751fb618a812f065d1f9e04b809903c902961cb8921014a21a41ca838b0fe2213418a87e7103204bc965832e8fcf213418a809701320eb48a287b9236e390c19740a5872e24840bc8097013602641c580a5075a38b41f487e7102a1fb4408481590fa201e29188748fdb0e2c1d68e2d07d21f9c06d809d012e026c01887ed102a201c41382c71f6a0d347e94827a0a20d34864480785160a444034815812e026c87482c71fb5201e2c781f30782201c7ef8fd71e521d5c7ee48078b1e0b1c0238f6b21da03a458890ea8fdb0e2c1d68e2d07d21f9c06d809d013600c43f690bd1c8a430485c81f307820a2c148858f1ebe1d5c85f47ed8fda334c37a8b410a5221423f6c28d075a38b41f4893111d51f9e04b82a70fda0e7c72487e68fdb0a9c49d87e7910e393c43040a587160e540bc809701321f9c1f488070fda0a9c40a8827127638f41468e4d014a23d2413c02f003e054c04b81b5073e209c7d182c3203d205615388868fdb0fa4017801f02a6025c04d881510961fb40978f9d014a21c240ac02f003e054c04b809b013220440da8e4b104e3e741638814904f1fec0978854902b390480e9013069a0a3480a48119f7e40bc8419085069a0b1c83f828d20f5201e04b809b01322054408831b100e39441d38fbf21061cec163881fa3262d02403c09d013620b441083c5104e0a9c28e90fa8fcf00bc1ca801f0716054c1cb892102f2201c40a87e71122207c728c2a7104d393e9658b40903f204440f891da59604ca40fc7e701ba034c04e801f0136208448e903502ba05fc40f8f530a06022a48ec17d0306415479f85210116415c28185509123026c04c8827054e40bc7fe817d20e1201e0178395003e0e2c0a98179012e026444882a7123a393c7288fb11f7205f4403491d872a0e2c017801f02a62244153891c9ca30b0c0e890729c9f025c04c8f9505863ffa726cfb11f7a0d347e24e4b812e026c7eb81cf2035392616282c11fc1391e3dc91b7168124ee04b8099058a0b047e048918136224449d81cb039e402249dc891012e026c7ce81c91f91247648e88269263027404d887d123224ec4984e45a17a41041a690b49c8704ac0f24e419c82390c1f48ff89c873fbc7c981cb1fe139067fa839f1fdd38fe328919892770a9c23190fb20aa0d3486649219276148c4904e3d812e026c04c8fbb20f60b0c83e4e3b8baa0b62465c6eb0e79224604b809b01323efc83881d11ff921ae4658891077621aa465c3b7078a232a588c493162124760da891c9c4f025c04c8e259c4a389a0bcc02f02f2141c1f84e358c8a38d2712ce25201a073c7e64e398e721cb271bd1950fa1389e71390769c6338c41a94e3586a638ce3318e318d521f0a717c64506360edc8d14e2d812e02640f14e2b8e521f42714c3ab07f5389e80181d11f8938960e481cb1f45187629a889a89eb187431084f49c470904121863a9c4345fc1d98a869c3f124c200843d26e611ba24bc4970802167421e4e1b812a12543844e198c8e19fa70bc053011538562e085bd1a45346e2db85bb0b66346a3e5c7cb0f6d384e2b3857e97db2fb48a24abd957a10d230fc10701fe3eaa1abc48d08922c1421d434f869e187c1ab4e11807a11f40544e0f8a4211aa0dcc1f1022606e2706c1252399382e34986ae9c13019c9b44e0780c200e2702c1030352022a701c573129f196c31d427785be0c2413b894e9c03126c2c884369bff49041854dfd823e05e26f9c31f07620d0a6f5c2f5079d37a68c9874c9b6f0a9c2ef90fc9aff0f148e14cdf82820d0a66ac25d068133060a4838d068532ee08c81c2990b177c33f4c818d0e19e263ec5d30c3531e637a832c98ef0e341a44c5f8cba140262bc68b0c25310618a83bf06a530a61d48342984b1a2c1fd4c238f72198a60dc68b0cf1305e0a684ea925f15c42b7803891e723cc4974c098cc62fb63bf83de97cf053c1a34bd7862e0e9a479c52911e52ed623086628ba3159c2e84bad85ea0f5a5d4c0690ebe49fc8fc9289002208b25c5c09701fe03925c3c101164b016c5434b118802112c585c437160b1a8403e4aeb820e1b82573c06709e61d0c8ba816895c7010c079845100f90f2e17183db078604c41e54ae18086111421b8abd8d4201ea15cc11f05712ace06c80d70bf92aae09281c2953f18ec11e80390ade09ba232c3db03da1192539c1f7069a058a51bc11903aa070a517c0ef0092120c05547a5858208c43d24a2180b6488250ec7610869284604982e91649281e1d8834093ef06ac11549ed821e04d2420c84104e9265618f834092a7123c3844951807a113c241807b1293254405442238326088a4a1c01d150d247e03780e4918b0e7c0f981b891770ffc21a489980de11a2378c21501524a143784883845a006421b484785fa45a241fc317074120f624180a8905f0cb48db874b07b91f3606b83d2859f0b4416786788f9300dc21347c789e605a23e2c70915cd1ef6384931a8f6b00cc13747b38276094c01c47b189fe05da3d6c3d907a11eae1a582aa8f4f1a8c03e4467877200fc233476f8b2a1dbc2f742d787fe10da169c2d70cee0b4a3d2c2df253e0aba3d1c0ff24411e8617e80e48f3b485c0cf479b87b20f3a3ccc6a324891e5e35486248f2300fc23380788f1f041c11244078dfa0f7a202c407080a)))) (q (q (ReplayFast.packedGroup 6 0x2aa74fc44b115612ec74ec45322713a062e9882691573a74225806d087e13a407080d511563a0274ec4bb09d240ac03684531e693a6e0eb8a869d330a9c8a04e9780de18d431485009d2b17841df8e189d273ccc8128449204d3a4607982e10e123824356800500f13a3e07080df005a49ac8f880269d1b08d43b245ef85ce17ba745c0e101aa39cc2654e8983ee4caa743c06d0d1d3a16853844921493a0e3dc91b723353a062648f369cff1d7493f91732512003c0b24e7b98fe3e22400c80b0cc616ec31e88050b82200272fc56d0b0d39762218f849c770bb499548298a5620a260dc9f71c76306a2d6d1b7066516a62d686290b5127de06a89f694e741740c090a2897710fc63f41d5802610f20d3c06d088e07547b98e5d1cbe0754223806d1ee601bc82f807121ae12cc25d84b902fe043473d86ad0d5e1ad490b92850e3a29cc8868e7f1fca01c486b80d5003a440417081a69cff01b47b9802b0e5e0afc15a8e7da1e60b0c8804e7b80da3dcc01f806f20be05fc03c494381aa250a73cce7920f2073c7e74e7983a207247e341d588a6075273bc06f20761f6e0bf900e895f18fc33e41d58966111c0368f8b0fb612bc25d80e103aa05ec0d281ab1e6a3d646bc806d00de3d140f5810d00e23d9470482e11ed90756223806d00e23d940378f45095e12ec21f87f501aa145427685611eb2089411583e91efa07dc1a682ed0e8a3d3c0eb81d51e5a3cd4047810d055539d611788749ce700b400e85d3084d39c6070802d24d539b6200846a87cb037c1f283d49cd7399c7988f2103963cba733ce671e4a073c7a54e6783a207247914e6581aa05ec1158e449cc703842ab491d8d4a04ca3fac5050fe9244603684471ee522ae03684471e691fd6455891d0fea398c0ae850d10da0e244884e63923a39923fac91d0fea0354455817b0456398c070806f0aae40fa585c019000e2c2a732c50d119d398e286889a923b24740708e598aae3962729c06f00da111c7a24e4d80da111c7ac47f5872e394c34485110a1a39343fa4e618ba61612722c06f00da391272fc4e920493976224844f2229396e35692030869394e1c2850d1ca50e1632b83851031394e3448e53072e393272cc06d088e114c7c54e4d923a19ac72684472241395622491209ca721b47298e549caf175c33c4e5580de20b41cb8e4d20c5394e0ae88cf0caa20b2417c315105d2b861ff8ae09ca34a1c1854e4f876a0de2726c0e10caa155a725c6c5082531e62fe85ac923b038448e8c789c8b390c7228f3300de01b4724c17d1e8139160378e4300da3d52721ce430302060c7fb4e43a01605fc81c4e4184f6472c0b44c79915605ec06a8e41127622ac2868e410a0a01b463c8c7f1f1d31e60bd8e43072e31e2721c1812166112c467815d071221b2720c50d18fe449a71ec181215138ee06a8cd384560eb41124c7f81c203542644c7980de41bc81f844b113524c6037806d1e9224c47ae493b872e08aa498c17d1e7124967bc906302fe40a2490c5950b2644ea455c51101c2037c40688ab12221fac49088190caa155c1eb9111078a1fba490c7eb101a038406f87f307aa0efc888891d8a0a155a488c0df00e201bc1b7865710320f4a455c80d0cce22aa480c3bf235223f61ee88f58dfa1f5a455c07100da0e4c41683890fd21fcc3f58315077e192c34087cf236e228419647f78a521fda450c2470531226e46987f5042222d2400c88710012246037806d20be3dcc0c090a4911701c4037831f06e9221e038887f8ada16aa43ec6b30eba112421a800900f521d617087648ea71d4c1164871a3420f7a434c22f10c70bbc11647a7897a1e9c3ba4861809e03f4045485b85f24cba42ac0d901ae1802428c40324d5213617280ed2511186629081be8c2b18543398618909707dc0b4483b80de05cc01780e49073136c41ac65d0c7520ce1bf8df2905b0e5c40c48278ada1612410c323027e0d1a20dc41b084600e240ac3bf07bd203e02d80ba900f446c7bd844522451f767b190d5088a435a3cad0cb21b2172c86f45378ca62062152cc790f290a8e04680970136029612e82d2814709741a4408d811a227c291889a811b201c046892081430b1c7ec408d814a023405080dd012e026c28288350aa23fa487b82c3220902860528689011a19ac32a88fd120214d4488408d8142023440a83ad09da0294344817901ba036c1eb855707ea087405141b38ca619aa051c09b0132422488883c5073e203c0ae90568143028448c8539124902862998541127d023627680dd0aa22054052817901a602642888225104e20b40ae9031011a20942998820811b07d404e8097011a026c0da81b310721f7448c8537040e40d47d9903d20760a8c15280a10146100463f482d8ff614cc3ff48278132422440d936b0ff5206e0ae906290331a243354807900e206441388210a4a206a40cc87d0c8a0eb404b809903ca04ac0a791bd10b1201e29588071032148c4104819812e02641d681e50256053c291891d10a92046805900103963e82052c3971242029440888191072148c41d48278a5a149c47348198fe20eac04b809b05b20b4c2eb82471032222c1c58e4f10c52066123838b1032198c3dc91b7168216f442d48198c8a16f443f4811814a0e5c4908097013620cc3f888ab0b7a228413082d28fe3) (ReplayFast.packedGroup 6 0x3aee1db8bec91bb02d446e48b5816a22d275cc3bf17d90cc618a833094eb29d43314eb78c960efc33f4eb5850e16a274ed19d107d102e20591d48487090c11c85869d1f467c33f44cf820e133a745c6a523353a0e2b68e829d13191c2f0867c9d0f06a41124e838ca6169273dd103213a157c8824d238bbe178c6914e7782ba4192739c5df0bc6371a2d6c5ad0f7139c6271863a9ccf15046c14c5f89c605bc62f4bd797ae46745a047cb8f96198a400c8011a51398e74191448fa71bac3e9867e9cbb082c5f64e598bc23862729c5bb1b7539361dd922a909f02d44274e2184c21632523ca490b7a291a6bfc20713491e9e07a87a695cf192c6bf47b384c61eca508c1f314211bc6253926a81d703ac378487d81ea21f2426c08f10990d5e07a8356815707e45734047808e02aa30cc1f50c3138562d98e14907b03bc41e495181de25423a7c0f90e9d1d1e24987468e8701ac3a14cdf8762337a6eec0451cf533063458e2890670ea466047ab877e46a2397c1011c41070603381c08a9f03a439740778056037c15e8029239a489c037806d095611dc0898691005a0384935869509263a1c038854f05c201dc34e855909da07c4013927515ca1eac1eb4141828220ca472c5230a522392693c05904dd34960ca91789a4316743a94d1d89520bdc0724d1ba6ca000c0098abc9a2f196c60dc375161718dc2d5494181e61d4a485c63906e9240e574807a91570fa411542a985820aa23a9cb0b0ea5193632686430c9237d2443c5bf0b72170c6ee48639002349c2ee8d2c900317842ef8d208fef196c2b685a48fb316c42df85bd1a4917ee68e8d1b1a2d17e611782ed04e913462ba8038897708fc26844b1824e47321f7c11f24990fb611b828a87cb17e407185fa8773167443140b580de01b41dc80b5087e038406a844b07ca13247a343e59ca60ee605a844b016a0ee421f806d18fe39721dcc7d9087e12c425d80b51156038406a806d0fee0ee40bf890310020f941f684c91eb50fb621f807100da31fc7b38595128a170c4a08e7318350f960bf843f10020434038806d0b1e16a41f683e51d1639c47ad8f8d09261004038806d1ece14544fb84ed07d210f47bf875d03ee0d348b9816887db038406a806d07de3d6c30784ce87cb05fc21f880112060354038806d005a00a400e8679084e15b444385870cb60ce41f2839b07da0eb47a88f57150e070c1a68e671025240e0368e8f0a8520063348667087e01c403685050fea01dc2798801120616fc4858e7318360e2433c8f5110e60f941a68f569003038406a807100da221c26489070b2a3d9a1dcc4b1016a200428283b90fe9200625887f70fb222ac08680b5087e01bc27287fd0a2a20043dc87c10e721bb42b1853103f2069c29585230a021b5c32e920d0fd620340dd92bf0fdd1fde72688ab02fa12c43fb4e4d915605f425887fc8d571aac33e47d9888e02d2378c0450de10fbe1f789f683a7074c10a44b18a0e02d445584bb0fb239c473181ab1c9a22ac05a84bb0fb239c473180e1096223fc2798e589cc710fc63f81ab02f60434038806d1f1a3d9c7ad8493080207ac73181650dbe1d842ca843c9cc701b427684f31cc63e3a488c1eb01ee382225dc7d900da12ec4888f768fb3112c05a4467a25644942e590f6877313cc3fc41a783f213cc0b240b5816a119c21f88ab00de417c0bf8c7f223e03d4086807121ae01b4031802b034e44840fc848f0fb2440417083b90d5a1c24049808f21e63f9414a82cb05691f66037905f00e2435c031836f221a0bb41a687d92469069e05a88ab00de119c82f817f087e31fc88f8531034e1ff407085070aad1e4628d81ba88cf10fc45580b508ce31fc3c8493b87d20f3a3c8c79102fe24ec4a1c3e913ed24ee3c8807108a6438c884913305c203cc744479180de24ea3a2c4511d391b760ee867888cf1e4484f88ab0f2202d40148467038e1d1445580b50f221b74233c06f207604340958e7700e2119c84a493b88a641b23c8c93b128612ec05a88ab00de41b4086818301e21e424a1c4bb115600a40e381c91276070c845493b88a602d23a2c1c31cf11b760e38942816b01b40378f4511563dcc49d87451eb207ac086817d02ca338c379843f18fe3e2407c84b1042a071c0e880b51e5912c62af81a6816b03e4036806f1e8a07ac086817d02ca1b7438e917300e23d9403180b5097212c47b687df05c2027a05ac0d5003a02d415f807100da3d947b682e101ee0c2a73dc1d101d602a23a2c06d00de3d14086843f1cf627dc036806f1e8a0fa47be81f700e23d947b682e1069a3ad407d8eb705561d140478f4f03ae3cb275bc06d091639c47c34eb5835603541124eb3826a3ac636986e88de307443784eaf8c6a13aa49dc4bb00da3e244558f73127606ac7ac8eaf0abe01c40368f6500de3d147b980df070e0e541ea8879069a3df2757c06d09da03842ab8f8a927713b4036806f1e8a10fc06a85150fea31fc7c48eaf12763d62757c17d0abe1ff2455c43f01c2035426488aa9d57165417080f7175210f4009801910e93aa628a8e9f89b613aa455c8ab1d3e01b4753ce5d1f0611347c44ea580e219642d54e5d888e397203bc53101c201bc036802d005218c431384ab24d6473428084f300ee23ea74fc4511d3d3a8e1a6873e9d431ab403c40ab858e)) (q (ReplayFast.packedGroup 6 0x1802589d0fb162531063258c40a277321c1db8c12a2730eec1ef4835863e20d2742ce851ea91e0677287811881185e30b8f06a1a3186c86886129c6318fc71891ae9d3b0a9c74e4dc98cc61edc8a48c9f1b923272892c65b219a18ea5dbd085176d44261dd8b92a20b00fc03d510386ea43f6091863aa1f737e41538c86a1ef111c2298f729ce3197473850ed8a6a119a874c5870c6e15bc2b88347027704ec01c50e386420c8c01c50bd8762107485e50cd864a4332839c07101be41ca868c4a3099143361938038a193128426450c18c021852822d0d109e641127e2c63f1f891aae31f86aa9d2301a474850bd829e42e2121c243217a1852613d0dd1ef24414831873f21512ede61383c5176d35f629c8d7ca17b4a4415e4ca9995214a466450b990420d1c1908038a16b053c1a4509f8ba60bdc12182bc924724f44918533121d372633f867d1d6e0eec5cd853517311a0e3418e191b6214d46e4416d8cba05b25ebcc8717ae2e3a84ec3bb077e2e5a5d2ceb7174a19fa4cfc3b7133d272e4e589d70a8227324edc9db13ab14cc4ea508b995641da68dc06b1a3542161df8ba587762e926b7cd31096635ba83dc7110fa1047632b907a8237046c08e863aa1070364115507f8ca616aa83ec1ab03cd41ee19383709d3b2d041dd8e9ca0f30c5c18a8b9aa0ef323c65a8cc5195a15042179120a0e701bc1e9836ea0e319046c94b5f96be12cc5a7506d8cb2169a4d0cc8b174e05744d050578c7e190c6cc4c118c7e19146085055820228825c6c0d707a92d465c685bf16a1414614e8e17052d41062da8df09c9f1924727502f8a8240ba81ec38b184940d632d85a6a0630efc1ee502f89aa463a1fac38f07e9407e47a867ea03b0efc2038eb6a03714a45ac50158a522f32809c6590c7613462b984d09f6715d47d94e4f8ef6452426a854109ee1a040aa8e4e856319240ae87ab056213da3e5c63f0f95403634583f2976b0e745da87d0854b0a94709457f8afe13aa805c25304c600e2804c65b050e400e2b985aaa0030bf417c85a89fff0e546124e0389c2380a6afc5251abd1eee3dd84bc9ffb03ec30482e523c5308e3228c229ff3192c3288d8a87030e047ef4ef9877e177c77c4ff7813e1b242a54d378a4a34da7fac50d16953fc62a08d369f6b2f841df8da49ce739cc7da8dd49fdf06c40f04fe1872e14da7efc14f06853f6e2948ac48aff103c2bf4fd98a6a14e46bd4fd78a4636e27e9c7ab233e3b924e5c5350a72272a655c53519551f4e3e98fcf8ace173a7e6c5291ab53f262948cec92e708444b94fc78bb219e21abc4f306ad3f168a6866292e308444b84fc18952154266fc39119bd3efe0a5826d068d3ef61cb8c249f771e8c02d81e487330e643354fb98bbe3ada211c4230b110f8e1f187d69f6b17746e54fb3850216aa7d8c56d0b113e3e32d85aa9f1b174c72f4f898ba616323d1c1e10f4607924a7c56d129d3e1e133858c9f0b0c5432283509f07167443a4f7f8c7e19143208c069efb05cc1b74f6d8ae209542c54f67816a2336466852911a53d9625288509eb712dc25c8b448e4b050c3928a2103c93d5e09e84ea96bb14a45ae4f538a522d7a5b0cb6116de14cc5b44b618a7214d45b04b5596aa2d5a5a6c5c316992d56294852316a938b6069822b1c5932fe06c8550994f32fc2928ca69e9f07840f280ff04553d2e2948523179920de09a883704293d1e8cf832e9e8b177c257440b881649aa7a0c28d0cd53cfe2948d349e7314a46a34f37843e0fda796c4d30c463cb2655c53919553cd62e98c8091fb23f433f4f318a8212ba797c2890b553cb68d984ea9e4b2f842928bce9e4705741cb90629a53100c23a4d199a5216f42e18d189a5337842e08d289e3f0fc42804d458a52148c6a24d518bb6184a52aca551aa13c762948cf094ab14ac2948a549aa335442968a689d8f14d47634f1b8a52148c6a04a0f8a56283a78cc3bf07393a2e09782051d15355678c85250a46355278ccda30a5235226c4c5410a6a36225abcb570a4a2daa78bcb6f0a462dea64fcc9f0a46352e2948d4a9e2b0c548dd4f1397de148c5f14c9f9aae14946d24c9d993a327c2928cb4993b148c2948c9c9a9b35342928d9a9e2315046c04f0f8ae209542c345ad8cc6091c2d64f0d8cb218ea52ccf0d14b214a45364f0d8a5a14ac6aa4f09877e451475c87b70aba45248d44a519e1214a42958a50945728ac785cc9f0a5a28c2515c5290a5628aa784cd4d0a5a2992782ca5b1aae14b45374a5b8a5214ac52d4f039b8635862948d609417282c5ab852d1419282e294852b1415102e2e9840a9e030e5c14b4eff8ba63bfa417c3bf105d3bfe20584749dfb178c323867c98470c543d78c228d9f1b3c3af4efb8a7219f277cc8fd1d6d3bce32d83749de315b476ec65b1db93bb612588a391464512775c6871597195c5654ee984962a2a773c24b1dcb0c541964ee3848e397a2e6c5690bc61732770c059150d3b7e18a8ed89dbb0a1c2d54e8b877e3a2a76dc101150d3b66123832c9daf073416d4617893e129c30b4407880e1f5a76ac26105a93b4e05a88d291470c544514ed182660cbc18a8b9c9d9f082c10289dc9d9b0eac16d4ecb8b5a198a764c5bd0b822d3a6bfcd7f14653b1e29c8d749d8b081475c4ec38b7a16fc6954bb58c7e2ed275fc38306dd) (q (ReplayFast.packedGroup 6 0x3e460368f8b0b3a3e42467c0b50a1e233a7f9c317074523ee119831911f5238e29488e29e7b14a447c48138a56204a769c50f109d38ce2ed86aa9c1701bc1a69062919b0c6411988cd10ca214c49bc7f5126714e4433492d8c7a1a0433e834d0b3a223432d8944924708cc47dc9230a7214d447d4915816a00aa47fc80d0a721fe2466c319046602d446688f18fea234e286802b919e14e446f401d80da01c414c801d0056315c85e85d304dd233618c8879070622341ca880b062a2434446815d046618f4038895710ae197c2d485db0cfa1f443888353117b0f14456487980e201b414e485792ae14e4486482390e614e444747fd8e720e822d6c52911e10c6605a8503119908ce05a88d30466140c47f423380e201b42d6892d0632215c119882310f205743fe83910539208e32d837d11150c662d6892d122a21e41199167126e190c0388f8f20fe208c68b83b50ffa0e0c45e866306321f0c8dd86fd125305f41ef489d89e643722d6c2330b5a227443c45ad8466459c49b864300e201bc0368e0b070e0e0c1be80b50ffa22f442b88d3228e1f0c37e89330b6624a484586370c520de41da83df02fa16b414c4933a2ce24cc49b4e0ba2ce24dc4998d1722ce24dc70585b31251382e8458ed29a2f01c403786370c520dd2499c5b7126524f68db83171e5a1a5a48ac233113b057470587fc8467459c49b864300e2198c3db9149046624b42d485db113a21e483f83b51a2d22760388233125a16a42ed9167113a24da119d167126e190c33187b70ef608cc2ca84f909aa245244ec93d1f8a0f1444e4e0b816a143c4694d178cfe24f2411c07100de0e1c68b47df81ea03e40c34319862e2272119c07100de411c1199167126e190c1c3839110f238cc42b423380de01c427680e1208e08cc2a8904e846701bc038904d093213b48b389370ffa145421f806d1e7a190c3ef8063046600fc0c1903313ee0fa4824904503f603cc17192f6846701c403787fd209a01b479e80d51fe613a482583ff008608cc42b838b029e22f41158823040a40ca119c7fd00de01b40388f3d22ce24dc3ef80d500c638cc43c8383117a08ac8198ecb2376083411983191c1601f2719c3151c660d528b3c0b50a1a234a89dc31b076e0d4285ec5d518ad427e54382daa117107c730507f80e201bc32d8f8f0c6e0de283ec56d00e241fa757c5d71d5e162a83bc5d3207b107c41345f99c460af2109c22f042617e243ec48d10f936260be8d889f7f0ea481e4eff87623efa023c0ed008d39fe2eb913a9c9b019c91a43cb83da0f2a3b6c0910ed937260338e7e9b1307ac8424cd5889e010c03d4abd830221f422491730e82005c0028abc98ff097414f4c4580a2022a5ebc3af19a92e3e2c28f0f08352db61d78678962f041c9584a9f8ba6161a4a7c12f23751c9629a91a880bf016c02f81de8487174c12183b104ca161c31b8be68dc705ac1ba4683862e0eec35244678bee1852203c62b0c5a04a2121c5d3080e0ecc1308ed505b602c484f8242881715bc20e8584880f101c23385f5081617dc2ed8e8109d213942e990bd083a15b48c78f0f0dc619d4338861b21a231fc8bf877d01a600e434181de8dc715b43d183d3004e4734341c1250c76253c31e8dc91aa9119e2038e8109d213942e990bd1e1e0aec72f8247083a15b48c786130c2a19b433a8c7f22fe459c3d181e7007206c458b81fd020e1df492781252192127c283907d0dc6253c31e868308ce2e3a341cc9f0cc61f0c37e87b91b121a0a203c5d31e1e101c33a9150880f174c85e91671ece4544336918f2286101c2c6858509d618dc314813d153d101e20e85d3217a0aec8a8866d231e45ec27487a303ce06c40fe86b90e4a141c83e829d053e01c412385830dc63bfc31e8b6d0bb639346538c4517ae0eec2034e4d8aa6198c64f87c30d561bf46c4908a96db154c30a84ad20ee329c6228bd71c9a2db283bc553193e198c3e186fd0f821bb483b8d89a272457a392d17b03ce362406b8724a31f174c6bec4251f0d119e6be846722211c96910822b03cd1b8e8b387250072450c371517ba44245fc876516ba41a1aba5ebcb1317ad45a62d1863a92ff0eec4bf50bd875a1a2c868861b043e04048a54ce5909e237405a88a310d92fae21290bc88cf119c5f54b8f990e304c6728b8f062e0edc35251678fce050c716513b8ae209642c34da38bee0af26c4d0830efa43026becd891afa368a838d13b19c93d5678380269d1f132430a464d8c9a41c21f0c77f07c139261dd8e8f16810b2615382c89c87390c7aa8e491e6517c634785f108f5459616083dca2c7107426e84eaa2bf457c8b0cc530a4a30ea8afc5230a5230e2622cc4518d14566160883e988b14a46225077a0ee422c2b150e78f9a08aa85dc67503cd028687380a12175454e88591190cf6446a876c8550c292e4604e90ec964f0eec1d14b178f9a4a441e946838e7246dc34192bf16822c5a341cb2711462e42203c4070d05454686888550c2517c68f792ad058617c241ec0491079453e11c82baa29b047c1f8514b9152078a876c403007111d623a856f0806162a62ec2fd07ad2fae62e83c517d542160868164971349ac0134409881249aa5b6cb6d16f243b45c44cdd82e60dd2233d0851b12119c66e46a58d4a0cb289fc7390f5e147c1d150fb85fa) (ReplayFast.packedGroup 6 0x46d2370c37b13291b2e0308b908cfb192c3c0466785c225022d7c64b1c6e46a22cbc099020e48722adc0fb0d95142e03292f689e300fc08781c901e206ec8b5807a87cf041403686e086bf124c20084348633043c0f481ba85e30fac1f38678842707e43e3420f88ba041486441c18202127c0d5ca87004a49aa0d2c0f300f900ae32191bc803b00ac119807100de0c641af91470f6e452400e88670a720e7435583b50bb6069442483790c6e16bc42e8efd10bd069600e823301c2155c18c835f10ce3b4c3f48539228e1edc3bd91490426083c3119190803b0d7c18c80e10aae08cc285855b05e200740bd81a503560e1c41181c1111d007618c835f0056142c2ad82f10466451c3db91490cc203842ab8f3d0a723a2427886ab11120e6c2ed801c85e308cc8a387c30dfa03842ab859707060e1c4fb82f1101a251c464821107be0f261da907e85e302d4321807100da14e435585db079222fc17888048b2f208c44788810d56176c1e444f1a28e1edc8a4864300e201bc29c839d0d560ed42ed83790626248427841c19c6602d4038806f00da14e43558597209e42647b481c12031165e037859d1f2242cc837902d038303c40e0803f1205156e18c835f0a1608cc8a387b722920c542ad8f190cce083a278c07100de4394827859709e21a5a333c3951161083e18c823306be14e435585db0696451c3db9149016a1984070855700de01b41cd820f07922014744801d10110f2603885a8841f451c3db9149073a0f2429c86ab0f821bb4353872b0c8605741aa8f4920de165424d87530fbe083c2b1455b9e7a08ca285c233228e1edc8a480e10aae142c1098f3c8a1708cc07085571e7a451c3db914900e201bc29c839d0d56448486e83b50bb616541b785a91101084e038853904260e721afc8e304650c6618c867d12190c661198319126e219218cc233016a23c418c835f0466142c4ab435f8cce0c640708557005608cc037867d10ae22343f0835f0ab60e0c831455b80da05fc1c18f7886bf1fcc4ab864900e201bc816901906be0fa42ad83788fe701bc49887f3202206047fd47f382fe060c81f47e182f608cc06a806f0456231c4988211202205fc81f467d92461fd2333c2330cce213c42b4667863204ac015823300e201bc3fa895710ca1924285888d115a04cc3909149073a19f41da85db06f218dc2d789451dfa252a2adc0710c6e22b40998721229219f42ed859d0b5e2512285c865062a057445e84318c9238dc1ce435f80de0d7c40d888c86bf21944ab807100de0dbc1ba83b506263d1c1ce43198632199c11987f50a26245218cc233101623fc3fa42139c1643720abc52b0465018e47a91388057018c18c850b00561fcc07084ed0aae1fd42ad823302ae42cc10886671015055e01580e10fe613b42ab8063063227dc89040638632142c01587f301c213b42ab87f50ab608cc06a807111ba018c287880b0456084484c40638a1600ac3fa88dd0a1e0c64285802b0fe6038427685570fea255c2ad88650fc208cc06a806f00da018c405822b04223d7481f90a902fe24b40ae8157073640443e7865b06be13a48db8945215a42bc19984310086084a3f9c50b00561fd43f9402b8a1608cc01587f30caa213e05a88d28fe7243428188dc8057142c11984ed0056215a333c50f11b900ae11984ed0632142c2ad80b50056144c32b82330a72223c27680d500de08ac47f821102ba199c81c455b8466231c3fa8655119214e445c450b8632142c45a855b0a0622e22adc3190a161fcc11985391191142e11987f30aba08cc31e86630f861bf41ef85290a16156c437865d112e23ea2adc2330fe614e447c450b8fe608cc285855b0c7a198c3e186fd07be02d4315834b062a0edc8dd812b09d6224c330831901aa143c115839b08ae429a285c7f30466198418c889b109e219c424823301be035429c83bf07aa214c285822b0fd20e6c10890a09137197449988528fe71fcc119831901c2226c27688c10aae233c45bc529116d233e1a5863d0cc61f0c37e807100de01b446783df07ba07f4613835f21c23e0439f9068919f01c403783b5070e0dba460c0b50fe62304287886c9183230431e86630f6e452405a87f30f56143c46f48c18fe60c64458c50f1169226e3f98319119e226c28588b49137226c3f988cf0c7a198c3db9149016a22c4285886c91631eac28588de91370c6432e88fb11721f2c44bc3bb112d1fce11983190c7a038406a807100da08ac45887f3016a230444d865d1172155c178489b918222c418c87cb016a03541158661073638f473285031135399627e90a89c7b22e41df887291830c643f980d504561984070806f00da13b42ab88c1073623368318e3d1ef12306458865b0fe60c6406a822b0c7a08cc35580b501c213b42ab807100da0bc445f85e311810bc63e586ab05e2084484c90b31eba29d424d859512811fce45883190fe61f2c1dd87ee9163198418c88cd11f60e6c4588e65101922c6095863d0cc61ee48db88b110cd23ee32e890e919b0c6406a822b0466038403884ed119a196c4a388c90aae203410890990b2a42ca466c4ed063203541158661046603841cd88c90aae203410890a8916304cc458431984663cf4466904511f61aac2ed8071119a198418c85a90cbd411647d88cd00e201bc75f83b50f95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31466288bdf076e32ca780cd150a5233da76ccb4b026630b2769c9ad0a5226c2744cbb90a5a285248cc4db1e19238647083bb112923ae8a291972281239e48c88eb0a46239a48cc5250a5224623f3c3b1029e1f9a481c9030f553a1e33a8e2c9cfb18b431b85a49cf30a1c14e4e65854e1cd271bd0a10302416a719c17f20411d1622587449c5739f47f248fb9cf223ea610cc211c563c9c1608f2a9c570b0c1628f609c1715b432985ab1e82397a585c62d161534867cc857d1f49335606d83d28c03036c06e8600990314342134c278cb60a1c2d5863706e130867948f5f058e3daa310c6750cee186a2bfc4d30c4215fa513c5d5190128965138c530a562892513c5270a46289a5c4c3af04ba0b525c0c3bb203e44e23f8c1031c2d1a863f8808c82cf04340b3407f80fe1a841af44cb8202127c26540cb819629ba563c6a100fd2b160fb9084950b03d466a4a6d88fa1e9a534c3f100660a2a520c3bf0b5d0a0e141829c946317dc58b49db8bee184a4e5c9cb13b627921bcc65b06f10e9e18b82a7074d28b61c5900c941b450415082d48f93008c3e449f7938214b44b149a3820608924cac297053202241cd496b950a2cc41538b80916303cc30588b0842f157c10b48cf919e481a257c535095d20de08681eb106d259e5c48403004d252e1e2831b074123e625488e291e3252c47888f892c30df44ca495781360bdc58b494b83a223e24a3d10d0b2a434a4a0c2ed04f122062ca8880926f336461083c5176524ce24d8d20926303a403e492d85ee0af239ad141076e1cd2491c38310352486388872306a6245631184f8920723d440a48fb9f4e403c0e5900491f33f2c0e48fc291e3073c83a433d87520cf41fd48e385fa17f2469c11302c9078e1d681e286130b0c16f8308919f4a1c18448c9885a11da463c5950ea523062008493086d22fe01e807a8747008445f427786360e8a118c231058209da45fc035084d22f601b80350652101245cc17d1f4122d604982df05824792458c2df061d1b4636886c0915b299c4b382111469226e5258a430a6a290244bc11f02e5224e02891869113164c43487070db6171a440cba9086e21be00980190ec9219e29c886590ca0844105896090cb268c1038a2c90bf217c66489ab040e28ea42fc85f14de08144f2485f8422082c4b5485d80ce01a41aa431d8baa0c7242bcce30036135c8424853872a4032427c11702e921260a48348904b0bec1f647e1843a0eb47ff47df848e228a342c68515891efe2fa85a68f0b0efc7e246e1850a0f5a342c523158d160671586808a97152c0dd920d0f090e0618f8380819728c406586770b021a143708a6d0fbe1efc53547df872e3ef414f81031d0d1efe339867714ce0e5c1fd85b114ca206414f86290d721622370c68514ce032c37085b714d51b862e985b314c91a1606585810cee28c47f08a6d0d0a17542e98a0514ca1efc8068297050a0a1c1eb46859462032c2c08a6b1fc229b43428a650dc2170c52146e18ada107c2c446858b7a29b22c0ca31048e1604532868514ce3f8453686e10b7a29aa370c68514ce3f8453686770ce6209411985d5140a170452187bf0dc20fca3dfc383071628647768a0c8dc30ed461286e10e4f1854373c5db1f891a1633b86730c8e15942d88a6b14d2178c39385b307e629b41da86e71dd6283440c8a190caa0c5452e868506591c9e1cb85b314d9160613285d30b0229a45068a6b0e4e299c3df8317144d1efe2b4864704ca283476c872122921a5c744851714c11c9e1328a0d048e3f845368edd11462862373cfe10cee3efc80688190c5a0d0c0d09179044a43ec08386148dc3130c08380e5044a0be48e0459f87521b82065ca3101961ee43df91b70dce1f847f08a670c8e212453285650e4e167c2d88a6a8b3f3f845338689072e3c0430d8613103209c442985db0caa167c521842f14b91c9e06587b9236e21245328fe114ce16c4535872707561f7a424c397070a206450c862d0c52473c2c38edf14191f863f08a3090370a1c14b47e194da18fc06587b722921ee43cf87e114ca16f4535868b0c26176c33f8a69076a3f3c51383c5054e2864502838310130eac1f947e194da032c3dc91b7101229ac3f0824704ca2122404c5b70b86299c81e8a428197032c4048a6b103629b42db85bd14ce397c532481b9fc20e5c40c8a670c52161c427480981961f84532868b0c36206c521885314da16cc4048a6690a70e5c22e829e903716d42e08a671fc229b23f0c68b1f1a186c309858d0946180442a82fb052e0a641ca805508b2022a065c0cb1012206c53587e10e4f1a2c5338247140a0e5c77588190c36184c50c86290caa12b42ed8a5d10a629941328585141a103c22b9055062a290c196842f0e4e44047f286e50586115487980730d620a72429c6470aca1f7c1d48a27141a0c5c1e28b410d0b1c848a4872b0d2e1a1427783529037202453385b714da206c427c5b114c921265138b411419206e1238265141a0e1440d8a190f9e39641e28a26903746dc5a08a2690133f843f040cb8756032c53287df0fc346bc53647df904a08cc7f083970d12299c1f983fb0b6229ac30d86130f8f0bf458b40cb8756098416a878114da161c2b68a670b6e16ec5358a4318ae1a2c30d84c301951e067f08397070a1ac414b437b86f6) (ReplayFast.packedGroup 6 0x66404541bf823e3e5408580330412153490581bf0952129c30c8fac8d93124c28ed26b1f5106fe01a86c9037e45bc7d441bf823e3e540f9854d2416042c01982bd1f3a0e7c28e81be8d93047c7ca80350a9a482c08580331f5a49ac30ccfa90c320e7c87e454d84120acc08f8f9503e6048c7cd806901221dbc04f904d0412047c7ca81f301221dbc0918f9b00d20acc04f802f00521224072871b0e0600cc30f8f971f3e0f6c18786030bfe163c2f790fc856700a401780e71a4203942518faa8413047c7ca81f3021600a401780331f5e0acc0738d2101ca3eac250849f1f4e3eb47d4867b0a4208243b5874721f908266908fab09423eb424f8fa90a42031490586c9037615340e382091a4a3e5a159cfaf02463e6c2c9811f1f2a07cc0918f9b00d21dbc01982bd1f3a08d41cf87690566172c7d48e8d123700d4244926a8ed302443b7891b16222cca091c55b1f4e3874091812100660a2c8508faf023e3e543b790e10db63c843b490e503ea3eb42508b8d1f551da60198d211f56127c2508fa91f5a14843b490fd857a3e72872ce1d21421b6c7908faf0936163c04892dea1c33874091812100660a2c8508faf005200bc07290e11e423fec0828faaa1c300bc01480e501ce3874091812100660a2c8508faf0936163c08f8f9501221dbc96f802f005203940f48f97171a187a0b2c1a721c205920b4c21302d243866bc8faca15f3eac30f81051f2e3c840c0844b248942b60b4917506bd1dbe16e8033057a1dba850c5a122d10d7601982bc82e307ec0b8835d1f452c360f78b0ca133163c39b8fa6a0eb024c16091e29b93372421a4d2181ea03e46905071888222ea720c0f701e634867cb86cf1e41222617288889623126c7d348cf89e610ea35dcf211f460f6c17180f11ec23e6446782bf05821aec7ce48898c0e0c3a43ac0f50a15030e061858f0d621dbe7ce82df1f3d030e0618b11008241222e3cfa507fe171a367c6cf0db70a447d046cf9f4e3e6c2ca86b91f4a110c1ff876f1f5a126421b875f23f217bc7ce86cf1f420a4c7cc88751f3d1b3e35c8faf11123e6c2c981a91c823e6469086cf10d210fc38386db0b8a19847544e4180a645b47d590051f4d22263038f9e8d9f3e6469088888b931b3c2e4487585ee026c081806d12ae3eac43a80e484f707dc033834d1c824a241558e69002a09ea720c00f0022390238ac60901f60b7417c82f51f363e7438a8f990bde45f470f50699f260da47d1504f824243f2826c48d1f4d1e6e0bd818107e23e4a29dc2df05821e6c46742b983f207d40f78f931f2a3e5c15c853b1e4139c617c8e1d00660494826863b1ce21964145504d80660be42d08f690515412e9018f690d623e9c2c7844b08752c362478b0ca0933e841468f98a08b1c147cc502d838e070a174c09305d24a2280fc4a30aa1381e2028e0686c33e841b08f928edf01b408186b91f4a083c7d38fab07fe123422088e7200a12a407282dd05ee0bec7ce876f1f353d0627f889694d306646054875845e0b8424680fb0952129c7d68fa9012a29a47cb81ef0b2a21d2534c095091a01ac7c88a690ebe49fc8fc928904ea07e40fa834b1f260ae47ca4a698802165421b453b9f2201ac7cf80fb008201f43569203242214ec7cd82e1045e22ac13a8faf069612a42538fad1f52386c1af81f903ea13b47c98dfd1f2914ee7c88f9f01f6010403e86b70db21ab490184890a76163c5c68faf0952129c7d68fa9012a0d7c27684f31f260654534889706d23e547d181f31e8114ee24480fb264a3ea42538faf0c1214ec26050198206187c7908f910082403a1f3c49907ce3eb2808c0211c09403e07a807ca00b3ebc7fdc3fd1f3d3f9607d860b09813f0e2ca822c9f2311242208f210d723e9270fc2c10615156e1b08fa08a77112424d8737264a10ec2ad8fa90a764d147d645c78b223e9469084431c021b3c2e347698b2210042e587471c3e1da4279927f1f263804221844b1f4a3c847b5c19905593da61ad8fa09d1b024c746471591561c520d6c1ad1f4122ae07d82ef089224ca3dec4711f490f9e249848d1f523eac04e83e68e2b3c84382c2931f4117ce7d583fd1f4d156e00982e50c1203ec246806b0d9a1ef436c88aa87fb1644223860901f612341fe843724fe156a1fec60901f6111c24683fd0ab71dd42ad43fd8032002430482e501f60ff418582bf0b22111c3518e6900fa08b47908f9b051e3e6416084bb1f390ff62c8844705ca182407d848d0e321c5438f927f0e0a1b64700843b0be613041fe84010a723ea48b78fac971b3e7c17280fb089224cc7cd8b8d1ec30a347d04b8d9f3e1124304848d01f63e64020807d0d6e1b642adc55b115714a4260419b8f62064e0cd8fa082e33d847cb81710326047c7ca81f31f460fa45c688aa9ec307a47ca819b22993d7e2ce83ff093610f27aec3b30162079a5c4c61b020a0a7a478c5d5171120464788810926f24dc63d83b7180d3d265ff8cd1076e31d27a3cf4717620f1460f4f47877e0eec5ce49ab926e0efc1dd8b9e933f25fc4cf89aa931b0fb414f497f92fe26325dbcbb720e130765d783c518391a66078869894e729cc7b84f4185c6142a79ec3ff1c013cae7048dc91303005c21a497f92fe2602794cb1f151e092c5f74f2787760efc5cd4f0d820a3112659c3bf2211)) (q (ReplayFast.packedGroup 6 0x39321e5cffb1f4d0f0e7d384ed073e05947d683b99f822e347d7439f82ca3eb40ea80c91f2600a40178fab15d612847cb80e503d6041479081811af23e9c0648f930ede042c7048d1b012a1114101c7bd1f510756014802f01ce348407284a11f55059618780191f2a0754101834b006605947cd82f905163874093812521422eb47ce80931f5e163c0648f9303f23e9c27980670ede042c0148e090d9a3fec3b08fab119e1d0c1cf8fa91172165c7cb420382ca3e6c0ea82f901923e4c0fc8fa709e61dbc085820305560d7604982b3954e3e72101cfa70566080a0eac30f03a9080e7d7859106b907567d18fa7021603247c981d50426338c0b28f9b03f213cc033876f05560ba47ce82f3044507560b28f9b01923e4c0fc8fa709e61dbc1a58f9f1f423904148828d073e3c847cc804100fa1adc101850b0ec2163c0ea439f8522112c790416582ca3e7a111c033012643f20b2c0c91f2607e47d384f302ca3c843678eab1f2d08262ce813082cb39040648f9303f23e9c279876f006604c42ce8faf02ca024c4968f9c82cb03247c9876f03f23e847d384f302163824155818106960d341118f9682632ea4437843c803304c47d1802f1f3e08240148e41003203940b28f9b01923e9c7c9839f091a0f9c30f8f211f2e4cec39f439f82623e8c7cf8209267602440b28f9b01923e4c0f88f9f1c820e7c2c7876f0ec504c67cf81651f3603247c9834d0261006600c8faf01923e4c0f880911f4e019c3b78489094e12a425186cd1f523eb47d58761080213cc2238434873f03247c981651f360e7c1a68fa306963e7c10483d6873f3e7c10481651f363e9c0648f93005200bc1cf8489091a0f9c072861f1e421cfc7cb439f9f3e04c47d18e4100323ebc0648f9303e202447d3876f021600a401782ab09e63eb442a88468263082472081651f3600cc1cf813121f90e7e7d380c91f2600a40178489091a03947d581050c3e3c847518f968413390400c8faf02ca3e6c0648f931f4e0bf417b8fa31f3a0d34098849925523eb200cc30f1f4e126c0b28f9b0b3a03247c981f10122019c3b783c30d9a47e43b0839f1f3e08241dc8f210032001c21e815d24290e7e7d3849b01923e4c0f8876f012205947cd859d0ec50d767d380c91f26042c014802f01ce34840728fab0942127c7d680ab1f5105960b2830f9c823e7a0b2c1b102ca0c3c0648f9303e202447d3876f06ba3ebc7d082911e42164496f435d812203247c981f10ede019c0d88165061e027c8b98fa7021600cc17d828b0696084c7d684a902d10c3e7d380c9005200bc0198489093612647d78fad05f60a2c07283270252138c65f4165836203241ae830f1f5606c420382f9073e03247c981f11f4e042c014802f09462c5c0728f97215e04143568f21242e06040b2430f850e3e7c0d8840705f20e7c0648f9303e202447d380670ede12341e1871d0c161eb4187439f81920acc1ae413181923e4c04881f102161dbc726817b00ce0f0c0988b33241a23141cf86bf038e0f2c1ec82271f2d101e0d88fa701923e4c014802f06ba0bec2038489091a03947d5861f020a3e5c7cf8f2108d7060435d4407819206c41ae82fb0566163c0648f9303e202447d3876f1f420a4496f8f2086bb101c73e85a50c6a04a2118c6db1f35088e7d183e90f05080e3b786b11f3a024c28541bf95c63e920cdc1a5000e09d2091c34d04e903267d380c903363ebc17d8f9b02460bdc7ce82350ede3f0a091c0c903363ebc17d8f9b00d2047c7ca8f9f1c82048c07180910ede00d473486c92511066e7cf8fa703363e6c0df8f2100ca047c7ca80c905f23e8c1798f9d1c82048c06b80910ede042c24d83c314221c740e3820307b20f6c7cb82231f41080e7208888837f047c7ca80c903363e6c17c8fa305e63e741cf8fa30d9e3e5c1ed8e4104620a3c7cc419b9c82048c08f8f950122066c7d6849d037e3c842c98e4104050826720859d040739d482241bf824601a408f8f9501221dbc944927f078647e47d3859d07721d8c00c8007069610f490a84ed02f605da0cdcb111c82048c08f8f9501221dbc7d3859d0335048e06480d7023e3e543b78029005e03040fa81e903e63eb47cb8fa3108e1b3c17c8faf1e423e7c7cd8fa7126622ac21f90c91f550326014802f019203941ae8faf02463e5c08385f31f3d048e1048fa91236047c7ca81e902463e6c1ae8faf0b26048c7cd811f1f2a02443b7802f0052032407280e7037e080c7d142099f4e0d747d781231f361674104435d819206fc7d1803521f6163c7d3851d041300bc01480c901ca039c0df8fa302463e6c08f8f950ede124c1048fad06ba07a47cb86cf0c3e3e443a98f2086bb02440cdc7630696066a104c09103ea080e99d876281933e9c2a68fab02463e6c101835d1f3a1224034811f1f2a02443b7810b04123ebc25484a71f5a3ea40fa85210802027c366920b019206ec296846a841308d4244811f1f2a1dbc01083b90b3a1c1c746876103ea08247d68401094a3ea22a6c20306ba3e7424480d9037e3e8c0918f9b023e3e543b7802f113212847d38faf1f5a16740fa8e8c8407048c08f82b304063c840798f9e84073e546908fab093e3ea42508fad0a423ebc36781df0b521b3c7cb8f9b1f4e16745318203035a2762104c48901b210dc39b843f1e42) (q (ReplayFast.packedGroup 6 0x1bbc67181a5032605a47d241a580123e4c0fb802d035a3c8400c861f1f2e3e7c3bc83db1f2a40b434c419380123e4c0fb81ad1e4200b407380d501a6006470e8fa106b20d8c0b88f990082114c2854171846e381a098c0091f263e8c0fb802d01ce06b47908e3b069600247c98fa303ee00b407381ad1e4206047cb861f1f3e3e9c22481710006004442081a480133e9c00486ad1f3e088c7cd82e1037e13b42ca84ff04123eb2004c0190012064c1f840099f3e088c7cd81bf09da0d2c00484ff1f59002617081ad1e4200b424c813103de3e5c30f8f9105ae066c0048a1d0e0d04c601680e70261088e00c81930ab60fc2104c499240600b407381ad1e42019421d843d0892004c30f827b0e1106fe00c8208805b00b47d341698086113c80740cd83d63e5a016c01902d2033401681bf09da08260c9817282d306b47908f9f1c8205a47cd82e10b2a0aa20dfc02d00de082424984991f5206fc7d642099f3e05a47cd82e11c8204c20dfc1bf1f56128491e8209087e1322104cf9f02d23e6c17081ad1e4239044998faf05ee16547ce85ef0e0e48443b086ad087200240d2402d9f3e05a47cd82e1035a3c847208f931f4200b42c782091f5e239c22582a90eae12647d48fad0192088c11a8fa31286211a11ac34d12821c0c90891730d5a212c00281a4844713b493342099f3e05a47cd8f93037e3eac1708e410936082427684f326723eb2016cf931f3e05a47cd82e1035a3c847208065005a3ebc2ce849b041223cc3b287630e12001c0ae8ea0805b3e4c0df8fab1f3e05a47cd82e1035a3c84251859511e61d5c3aa8fa91f5a03240168f9d0bde48443568ae303aa3e92016c957005a45ba0dfcf9f02d23e6c17081ad1e423904224848d118d05c603287092512142c9aa86ad1cd2001c922815d04e905a60d68f2102e20bec7d781bf02d23eaa0dfc17105e63e7417d8faf1f3e39040d68f210c0e3d847cc87a5061e172c38c8fa90d4611c40df417180e2088c7d5923d1f523e9c1118fab00e205c47d684a111ce03920b8c2231f5601c47cf81ad1e42239c07284a31f5e1644172875702e23e82111c0711f3e06b479088e708a603941888fa707fa3ebc11a84a9094e0a2c7d68fa90696088c1b084f3215a0d7c00287610d6e0b5a188cfa70b1e06b479084531f3e182c72083fd1f5e12a42538fad1f524c943af927f0ec21c743ba86b70e9e49147cb817b04560f6445883111f3a0e7e15f84ba861f0b7c70f417182e207e47c942d78892403a15cc79b1f2d0aa6225875284630b9494441ad9f3e08c47d5810511ce1b3c7cb806d1f4e0ae40d68faf0946039417d82f705fa3e6c7ce8fa30bde39a438c82a9208906b67d382311f56181c38285c7035a0ab215cc10511ce01b42ca85911f363ebc17d92b0846308c416b8f9305723e9c170848d088e16547f2877524fe39a444142d785c239043678f9703d63e9c246844711010ae63678f970032157c5348fac8557123422082d684f707bc7cb42359f5e12a47d6806b1a42122411b823f1f323e7416f82350c1641d211ac0e30572088e0fc81fb20d1080e0ca817283ab115c2644165889638020adc1ef1c3503267cb8f211f3e056c7cd81651e42032423541659f2e3c840ad8f9b01923da41eb415b81921cfc751834b07ae3e8a064c2fb05fa3e6c7518fa2803300d47d3801909121b2200cc0c91f261dbc0858029005e05947d6815b040608d47d782230952039400c8fab0c3e04147cb8f9f1e4206044884019840605947d681d502b600647cd8fa701923e4c3b7827b1f2e07ac098c595026109ee101822302ca3eb40ea815b00323e6c7d380c91f26019c3b786cf1f223c847cf935504f61d7c3b091f90d6e066c0ac924484f73e9c7c882351f5e05947d6815b095200d41af851c846b3e7c7d380191f3616740b28fad040607540ad80c91f261dbc014802f026207ac7cb86cf15d63c844558faa8407056c00c8f9b1f4e03247c9876f061e08d47d7859d04f63e8c17a8f9f1f3a1c542f78fab0e0e1d8424b8f5f040508d60ad80191f3603247c9876f02160bf417b8fa31f3a07dc1a68ec082b705947d684ed046a056c0ea42359f4e03247c984ed00323e6c0b28fad005200bc11a81eb1f2e1b3c7e08f211f5e056c5758fab11563e7a11ac0191f363e9c1e18fa305560bd417e8f9f1f3a3ebc04982351f050aae276839f00323e6c155834b07863e8c7d3859500323e6c0648f9300ce1dbc0198e8d1f3a0ad46f582bf07b247947cf42ab9f4e13b400c82ab1f350f0e7d380c91f2613b400c8f9b069a0aae15582230b2a1dbc00c87631f350e7e0b28fad005200bc04a8fa9094a32fc07242ab82ca3eb40adc0e30ab100660b28fad00320bcc7ce80930ede3e7c72080c91f26019c17c8fa303ee4a2467180e30216056c7cb8d791c121d0445c82911e41056e3678f2100320bec7d781651f5a3e9c5c6915b1f5500660b28fad00323e54093812501923e4c3b7810b006638740ea815b073e3ebc850822309520a2c1a582ab03ee3e8c7388556873f0f2c1cf4169971a3e9a0adc39f1f4e40140648f930786056c0ae81651f5a07547d380670ede042c11184a9013e45cc0b443c3873e05947d681d500323e54093812501923e4c3b7810b006638741e18f210d9e3e5c0f583cb1f5e4284111828b0696) (ReplayFast.packedGroup 6 0x8841fd440786361eba1fec48d097d0fd602484130da202a21f3c3bb235e1f2c3e1855d0dfa44e21e5c24b0787391c8d743b980ea169a1cfc3bb0739003e345800e86671134199437f8b7e16f4699436385fa0d8c8e483ad11510dee2468abc86cb07ac10a436383c60f4a1b0c18309e10d7631b8327064a106c730435b8d0e184a1acc68907520fd2199c4830afa33b2188cc2d04223052187c3b7078a326217bc4951c1d0bce16b848d1cb5016602e805903c90b9e069822885c3173c46583a0857342745d54005800a221c15c85c10b76376a15cc8871bce15e44439040856b068c78642b3925e1622157c5d504be0b6a154cb8f1e1e24bc20d8f8684f71a2c2ea861a84eb16242c686370cee0d1a11fc3a918ed08de2b68422846b0ea42cf805d06f5051618f837f028a0d12118c3b303c1088e31f8da4842715cc2d2416d863e0dfc0b64209875e09744b041fb896a34fa0dfca610a5a34fa0ddc035004a054a0d6c6730cee0fca0d2d061204e05fc7bb419b8a6636620cbcd770a7236720c9cda11fb236e20b8d1790aad05a6153842f21e5057e04782df0586478a084c2e71d19030e2eb858a8057030c64f86590056312418d83c50c7a46bc7e287b70bb61cac8e285a8819b0ec45f3402b805603344cb8c9f018618f48a387b70ef640bc62940cd8056194c2878c2d0b82318412185c318cd00ae0618c9f038e196418d83c5019a05a48d78e350f961ee40b0815f0a8246dc39c810916d600ac7f98b410376012c7594169878a272c3e5416381ee478a098c94b257e0abc0cb81ba821318b466f40cd878a0c6c0ae8e3081930a9c4a540c38cb6194c31e86290c5603245f780c3083e13ac2c4812b029e091c7658b1e8193196c32c8bd90c5615e42e08bbd228e1ee48db80cd02120324091c45709d5042632d85bd17ea17045de8c9f0cb22f642878987228e1f0c37e887710f6189c15f85d522ae1a2c5d78b9b1e4e44e44538fc50f9603dc10082e50a8e478a066cc9f0cb619645ec91470f721e7c2de8bf50c4e04242ea91570d160332084ca8f0c2a176c5f98fcf054e2e6a066cbaf1e4e1c9a064c12b029e2c7c794833281872ef412185c317e9024e414823280eb18dc31483708077175c1308e5e805b123c0fd8708803303dc118401192fe267c1df83c5131d003e1d683f6801303e44a9400787520dea002c5fb1c2a1f646974003801e0d2c0038f9b00123e4c0d68f21000a3e5c0c08003019e00b40738f9f02120b7c7ce8fa70d62030c2c78fa915c21ef2007c0071f3600247c981ad1e4200147cb8181000600b407380191f3e0b7c1718f9d1f463e9c11f844b248a003c356879d1f29003e0e18f5d0569001e00182e11f3d00160018f9f05c63e8c16f8f9d05ca3ebc1708f9b019e00247c981ad1e423e9c00286ad209613b42798fc11f5900160168f9f1f4e000c1708f9b20324122001c0031f4e00247c9802d035a123424d861f01923eba001c0031f36003c0048f93005a035c0d68f21000a06047d08f9706b624ea002c0091f260014066800500221ad438e86ad240600247c981f91f5a003c0018f9b1f3e00b430f800706ca0dac7d3803b1f320acc01680e7061e180c3048ab31f5d00ee016861f01aa034c0d68f21003238740b88fa5089e0ffc21a84ed0771001e016800500123e4c0f88f95001e000c7cd8f9f01ce035c0d68f210032001c7ce853b2091001e0e1821f1bd500160018f9b06ba3e7c0048f93005a039c0d68f2100ca485401d8005008601047268fa51f320d2c0984003801e06b479080091f26000c7d081811f2e0fa403a4003801e00247c9802d01ce06b4790809307b2000c35981230d8e3e5c0f586990a560862001c02d01ce06b479080790022000c003412387d23e82049c00f00eb1f340164011805a00247c981eb1f2e187c07381ad1e4249147c88fa6800f3e7c0048f93005a039c0d68f2100ca1c2494492151d221ab47348007248a08b42178fa6801f3e7c01680e7035a3c8403280091f263e8c0fb8011251239a467187090dde1ab40078f9b069a38ec0cd81a500ea0822007c00f00123e4c7d181f7035a3c84032802d01ce004438486ad01263e94091803b00823e64098c237005a035c06a81ad1e420064145858f17223ea43ab8fa68247003c0048f931f4607dc0d68f2100ca00b407380110e121ab400c92150f363e5c111861e812706b4790804302c500460078fa300123e4c01680d50032024c04a800300223e747d481311f3208e43658fa502c61ab490881231ec23e6a0b1c02d01ce06b4790801902d201e430f82b8826306b41238299005a3e8c00781311f2e187c0d68f2101263e74009800301ce1ac4229807d0d5a480c84c4131835a3c840488f95000600247c98019030240b4232400f80123e4c7d181f7005a039c06a81ad1e4200641a581311f36064c0498095001e3e747d4823f037e3e943658f990426187c7cb818102c5084e04a8fa9001e000c1a580091f26088c3569217109613b47d3821324ce3eb2111c1ad1e42082601680e708a601f20b1c16315d2481a0dfcf9f032602447ca80931f3a003c1a580091f2600b40d68f21003206fc30f8f9707b640b444241bf805a039c0df86b50e3a182c1cf830a837f06b40b48f2083270d2c0048f9303ee00b407381ad1e42019438492890d5a)))) (q (q (ReplayFast.packedGroup 6 0x8ac486837d042222340ae90330b2a40ea27bcf6709ee01da0abc4f71289024e7b385031ece14340498f67104601dc1be82331026055c11f823306de20743f2815d042238bc40b4509819a0f5631c84ea81bf01dc06f83d511ba0e4c37044f7872614221eac2330a06037c03b801d0a520e4c47b43c984ba033206fc0df016a01c42d485db07923a9474b85310d56140c46f43c980e216a42ed890f1f8a0ed483f8e3c81bf02d406f83c911bd037e03885a90bb6451c3db914901be0ed483f87f5047e451c3e086a70c8613b41b780e101aa01c4037880d0fc6223c0ae83bd046608ac2ab8211030e40cc81d903f0eaa29d206fc0710b52176c11f91470f861bf43db877b0e56190c2c7836f016a037c037806d1f8a20343fc83d5111e057471f8f43069e419c31184f70932199c1ee47f980ee0df441147f58ed608ca1e4c0710b52176c05a823f0f0a3f141e4886c8fdf0edc8b291408d33175c5064513818201ea03bcf670a060dbc06a822b04661fd4289880b047e1fe400e914706561ee403b87390fd61a640a783b103c21fa60d888410fdd1a663fa836f046614ac3f2436f8a1e3d9a03bc06f00e20dbc1da8d170d3201dc3f488350ff22ed4406488b83de08523fac7f510673d9c411c50300391fd60bd80d504563d9c289823f01c201bc0368e451122140c0a78233042240e43fa890d09e6155c46647f580de08cc108903900da01c421c834d10260dbc44583b50c7a30221a6c34d17d91c8e0a783b109d618e41a145098a120072289d0730a251b86282801c8a2708fc06f80d500e201bc03683d50dc2142411987f51046144c47f822b042210e4252834d20711b8606f83d5047e02d4370807110da237c46b83bf20fa1c8a370c0710dc202d443688df11b60efc343866b0ca61c8e4a388d88dc3180c37080b50b622362370c0e101be01c43298c78847f22dc11941af8a22143c11f839501460ea48da8263106606bc4a186e10e4625a642585bd14a11c8e1ca8511047e098c05189688dc30e541d491b5184a40340d486e1053913d639184f484430e541104943800a250c7ff81a905390bd617a878292ff25fc61584b7186525fe25984b9188525a60d78a5883cf14a461541af875205241c691b50a0e1e8c10e81e71bfa06ba419c3211065255e18d8317163d049e09387a292a7057433e49438516035c07182fb1d1d00a601a8029118a1ecc4b0454f88fa153a4a0cdbd054e318249dca6114ba1504537475b84621d6a499caa705a924c668c8de31d8637da469cb6111a62daa009cf2b0026372248dd0a91fd2072c84444118c861042260d14309d5105e3ac86c5082d124624886090981032e294852d0195242e7198f6e81470ebc05148f39ce63732425c84b14ae14ac6a947d9813634723c4c0910f1103ce0798e5115c51b5636a87d91451234e5bd854116c5233e7888dc2919714d42998cfe918f33b42968a448b07160c21344f1a2ea1afa03cc03f01e2060c03c44e389e2138a462c37d1be522e631c84dd09be402c06648998c5a224e31b85a6910f19d433b8612910719d433b88828837106c1ef48838c260ecc33a867704c2220c7104223912622e444388990a5646f42938222913323141d988991172224c44381330dea1f0c1d991af14b523161d988c5116314ac45848c587662312444c527111123162818a430a4e340245fccb3186d22e61d983af1415224e1d783b31126282a44cc5c10b76299401d8a669127141c4498899076622c62918529149922ae2948a52913314ac449c3b313ee0ecc0978a6111131494527488787662892442ca39168604bc4d448839cfe31f45c3849a9103389c415487b991a170465b46d58fb21b5243bc25104be00e23ecc7d914760f14509486f98ce16dc631484b8a5214b45354841876e09da414cec916a11f661dd83b714351ef688790ff0c12444a3d6c9e11352082c4b4479d839244e23cdcf471e911e461dd8ff28f0718b431986390bf11dfe31b862d0c6618e47118aa7125a169a3bcc3c523511046322863f17bd07ee25c81fa828f366c2088d3e827304e40a380388edf084430c436183d20d823b5c6491df50c2607683088ed30eb479b476583ea1e423b1c4931cd91d7e24690708427196410945f1a41217c20c5c18b11251d5e07488be8ea700f4498474783221c3a3a1c65920050c660e483188c9b198432647418baa3b3215ac45d05691cfe313862f0b560f92234c10700ee239c2344737876243a2393c32722051c6e2488ffc8e2b19c48a547078c9240ba326c63f0c991c162eb8ed48db733e468485391a011b464c6829c8d9f03fc59246cd81fe3a6a364c05d23591afe0f888d28d77016c2018426814f03b46ff80a68d6b110c79e46998c56242a30fc14d027a134230cd1390efe46ba2fdc5d522ad17ce1db858a8b9f1c441a845cb875a087c1fd4497a17a125c13d45c782ba0f1418d84308b3b0ecc513459796ba2dd22c5c31b1c7d12a625485fc8ab704ac7f74559850e3afa2a6c2fb053914ee1d5900c8a3b43e47f582c3220d13c62788df10bc637da278c5df0bc237b2271cdf51bf617746fc44a59c6e3dba24dc92d05a5125e25183ab201a309408387a088d709c414b4465957214a455a4439a122411c0c08f6288470be4145438187620e020d7c75b035d106e8d083508443) (ReplayFast.packedGroup 6 0x190e1f086430a4635d2321c64320350ee632d83b88c870a1c32d83830c8631d41dcc5390d561f2c2ed83b50771231e09e80388c87190c33187b9236e2d04123892287c30f8444cc66106f314a48c1415582aa0de2230c52913850f8623083871ac20f84303c52919410f8633083e1077614a48c044618b86181c44c8c27076a231c46c83e108c12266330835b06fe32443b789b28c0f0a1c32d860718b20a1c44c85db0b861984287835b06fe32441dd8fc48c0f170c33083b511b60dfc3038c9091b7022473c446184220f7c3a68461228e140c6c743e187c2084446c4607a35e1f0c37e8fc50c0e0f721f0cfc5235e181c1f048d9916e27aa46bc5db1d69231e66888b78dce3ad244dc2870cb60c7c1b883d305fa3ad23fac31f000e1fd4448c11706e91c9e3938cdc828b098c0a2488f9a16170c6df47f58cce167a270c4e10fe921c678e8d0e906f05f441b434d836a207213bc77d0c2908c65678224836b08c41a6888f235e1ee439c889110e20f1413b852b036921c64388891943e226c573488f8462223a1d0c3a914590d361188e88836b06d4680423184620e841a6457f84e2176c83643a19e0246bc3db9149108e079c1e2881311221c942bf83c5235e1ee439c8b4907863bb441f824707422ada2bfc3c5235e1edc8a4872506361cac31f835104e23f143dc85db0f2618fc68285670bc6101c2bf8d0291230c6c8d787b70e5618fc1e2835104e23f142ed87b90f26343c2b385e3080e34342bf88b7169515fe0a7857f048e226406643a185420c72118c30f112208c40f383a1191e2b9c29a8c8c917f1b6c29a854119f522e63f3880487430c6c0e391450c320e8471a87b903fa05f43b791b70e723b6459383b1029e3fba118cc371a3e326468a91451d761ee40fe82110e7226ec13b81430362078411883b115863bb45a948b7a36e1ce47738b4112962ae412382a10baa0ecc16a43a18636451457387850c3238d43dc87c3093a1ce437e894b164e229c16f83a091230c3c5e48b93174e2ef43b78bb51306141c5dd434d869a20723b6c15d08611d960ae85410b5d0e8607b876c869b0d6c1a683a106fe224452385bd078a1d948a24891869a231a447ca4b0a5a33da3b2c7b90e7209dc0da8d0687433a241a6c35b038e0d3400283a106fd0d361ad834d038e347c5df83a1000904261e2831b0c7e1e148a28ebb0f721edc3e18ae703de1ce439586fd093a252c1a888a701ee04221d0c64b078a0c6c2c786631c6a2b9c3dc87b70e721cac13b83a106a2044c2f786ff241a1d921bfcd1f06fe34c2187c88f174e223c1878c14911f22fc1db8cb31791223671182ba90f30e8c00e48778a562d2a439c52b136106be0a481ae84d3136c3fa42338466290c2948a3c84af0ebc27580b509be13741348257007121c62968c2a86af416c7b79111221e4084886803f06ad21b616f90ca83cb47340f24847977a14a45dc41e783ce30b241acc890a52323a419c3b7042221c42c548238dc20dd209dc13b1a19207667a85291a25205e5a585291689204e7e48d0a901b225c7a7435b86b630d2405c14f118913064308298882b1054675401d803a13023ecc01d0fb11b2600e86c8900b007445c47f9803a21da09cc01d0271187e00e861e8f8f00743e34497803a125a159c01d05650d7600e835c89a3007426847f5803a404a3f9c01d24791fae00e8e068d97007436547a1803a1e823f4c01d22491f9600e892e8fc7007451842a9803a0aa239bc01d0e6d1f6e00e90e28f6700745f54755803a42e2370c01d2199199e00e900a8c8300745c545ad803a2baa2a8c01d0f65142600e884681cb00740724039803a00e227bc01d228510562928d0088270814097891c87ab3bac544436f9dd62e4a1adcc2f0b7a30ca1a6cbc50b7a2f1a13cc5d506b508fe2928d06846714b42938ce882af196428a413b8a5233ba09bc01d029604ea070c2892069037e08b8172818b413c0b9406d8c5a19aa00ec01d00da0e5c43c407187fe104a036c06d018a208a036c0c5003a01c40368299053a091c1c18ce481ab1a2c63e40c5803a01c4036838b053902d61ea83468127053c284407da11a431c2af90c480ef0f5c0d6406f8bc61f4a00ec07702ae08fc06f836f003a201432086630f721ce4049883307620df43f5814f0fd23d3a00ecf670a0608fc119821106de0354115806f0126038400e80c500fa02d403687db1eb101f603e806f02ae01dc11f837d069a21ca067c48d086902d62a884f30fe501f6037809306de02d411f80d500e201b4119822b042242547a8817f200e01f484b84e92126010c1ff82f309da03160a7801c80fb0dbc06a822b00e201b47a890950466055c7b380df016a115c849804307fe01f435786c50b5a16cc294841480fb0dbc06a822b00e23d9c22b909300da3d44571908e80df01c4037807d06de03543f1822b206501f611f86e10cce0314067875509ee024c0e380b50fca1ee43e091b70d4e061401f807d0d5a1abc908861104f208b400a822f1dca04da3f2c0df02ae3d9c8a38503120d199e3aa84f706de02d406a806f0fc608ac81d8667206d1f8e370823e8eab08fc370836f01aa01bc036822b1e7513de11f84f70dc3084411944f786de03540378595045640ea0abcf6701be0dbc03b823f01aa01c4037815709ee202c28188230466)) (q (ReplayFast.packedGroup 6 0x371c2948d6486bb1974154c28710fd05ae473858904ea15bc2b880c48253282c64f83c322bd02ae212841d1e5e0e1a030c0290ba6239c0308f0f0552008420f84f71eae018401485d3083e457447382a900423c3c27b812902d602ac275412980c200a4473835d0ba60aa483b841f00423c3c27b8f890a061934123915d085a04a40958ecb1415102e5c390ed16490ed678788e706fa0c7c1328587068a15bc062420b915a081410589de80c300a4330824304660184014866104860da62dd8289876a0f32055c11702a6017405541399dc20b62055c8e70b1a161c21287e48103330447390bd04f61f1c29d40618cc200a412185d31d023e34055851500c215b432d88e7081616ac3708289007213dc09c842d010102ae01480ab1d023e34030856d0cb6174c473857b0816136c3f4866d12ce1f3486840ab9d023e34030856d0cb6163c2e9834b11ce17c420585ab05120a3c1c380390aa634a446189670d2a042c34e83690d2202ac25545f18d163a047c680610ada196c2e988e70af6102c26d87e912ce125c30d8105020217c21f0c52d19450dae8d787c30dfa1ee439c83bb07864564453420d8b82394a03ac5291ab100a61b580750c060f8401485bb0c0e370c6618d0b0ed2202c5b8878f13ba140c6c091470f721f0c39c86fd18c20eec1e18619114e3f1441f820d0bc61e923c7c3e10c0e00a42dd850f1a15181e1f086071e051da61f08a508c0f181c1f083e70dcf14a461e460787c20dac303402987c200a463683e10052377c014836b199636ec3b789e707762ed42838d8c879b0f3453343e18b6600a41f08d4f0b5b14946ce43e1805216b42d983e08c8714a44e245ad8b5a00a42d983e70a5230fa2d6c36b005216cc2948ca287c314a46b443cd8a5a353a1dac52b11550dae1e683b506d6176c7e28c9e879b0f3403a8383201a034432183ad0f1d0f3603a87e10a1e05121b5c07507061b9c1e6861511ce0f843458c570cee0fec2d681070cc21da4828836906d61454280c4db0a011da637380750c2a1a2c62b867707060fec47383e1043a051239fc8cf1b351b9e1c180750d571a2c0d686128c871a2c31083f28af717d42d244af8d16176c2fa85f71f8a03941da8768892f1a2c47389db01c90f861e6835a87a73f148af83bb19390ee631a861f02450e1e27b87e886ff04bc49d435b8986131407243278c2a4d5c850414594a2170411940c582a20f82014c65b00ea239c14380290e8603141c187f5092e0a5c73c80531f6609ba062c145018a0f4c14385a9018a190c8d787b72292176c257887a828b0a1c2d48145193d082631a8f8e828b176c7e283bb22bd03162818028810b2ca42e08b2e805301d401482870cb6239c1c18497124639e402980c5010a15ec3f88fbf04dd02161c18e791246014c143865b11ce0c9c1ad808509a20f343df80e4818b014c1c182870cb6402404487f50af609ba014c6610052145401480c5050e0e1c0a2815504120ee4141cb4b0b822dc2104cb470b822d920aacb530b822dfa014c0c500ea00a40aa828304122cea141c2870cb60c7c1be837f06e108263738b388053031432d828705061aac39f8b63139a361418f802906fa08241138a5d06e247bc56a8c49040a0a9c84d473f82aa20a4355c155118a1b9c0aac0c502aa1aac5bd4155818a055450786ab86fa226a0aac0290a462dba062c155018a0f4c32186e7195e170464546439986170464740c582aa190c0628cad1d6a176c65586aa818b190c0aa86e7235e1edc7859009050e196c47380c51c9e32d2321cca902ab190c33081550a291b9e8d787b722921cfa0c2cdc30b8234520aac643193e05541da88b682ab46bc3e086a70c7e0a1c373889910ca29744e6812f129e08140c2831302a9219643286190a56288a44cd1af0f6e452439f88299d6a176c8d787b722923f1479888288dcf22644628c491d6a0eec37348c5a35e1edc8a48eb50bb63f1425783bb188d2266143865b235e1edc8a4900911ce1cfc75a80c50bb6393c7e288298776314a39fc8d70ed50f4e64c85c119a10a0e1ad838701120a0c1e946e38a5628fa321c3870cb60a1c73c8199183515ee019832519b90dfe1e985f71d690d6e1c38c26828b0e1c143865b064e239c0a241418e320c2a03ac14100ea16cc2de8dc70cc214a48c24083883200e203ac57b00ea19740a085c10cc2239c14383830e861fd4041837f06b620a41e18247052d020e1c180828af705042de85c10af6344464a81410b8219841bf80750b7a141c4db876f06b515ee2818074828b05142688f8e8ab346dc18b8b410af61eba03ac1410b6616f403a88991b8d01d633080750a2a05042de85c100ea3444330828719fa0dfc1c383b880eb143c32180750dc5031631c86e10842305a03ac3830cb60a1c75a85db0e7e3f141da855900ea0312371c643028216f48d787b722923ad42ed86e3198e1dac65846e39f8a1aac1dd8c670a72313a321c1410b7a18be7eb8dd48aa33d4c5bb445f8a5234f21f0c13f00710c9e19386e285372d046f488a682830a6c6a640298cb605041d8831f11ce2314014837d12c20a1c2a883750e8605ca14dc29b06f314a46ae429b94a2202c330837907c20e0c2e186431f92020e14387430cb6239c76e8eb50c5e18dc2ba807511f2238c2518c5f22e2020c14d87eb08bd) (q (ReplayFast.packedGroup 6 0xe9e22e861486bb00a41ae43a180521e6c2d989aa86d7377c7768b8486d300a45ff85b3180d032e0658f0486bb2fc42d98bee819701d401480cb083e05ac7c48247074e0512065c061019600a45288a2b028a16cc78483cc819701841ec8a51019616cc2b8434f877e3adc2f185931f0a165a0a5c7a517fd022614f829d07da0bec17c86aa80c3327c044807500c2053c0a588e7100a048c30a85db07a50c4e0a783b10e460d0c0b1c42108321f6a0a5c029011201841c583b10369018603a90770b1e180c0a58c9f00ea00a40b1850f00c2181c08483e7163d018601483130d0a14a40304313878646bc3dc873904960dac381862e82c71b9c18981630c0e3c245964163a35e1edc395863f062a3bb442e8aa91062058c54d4313973614a45ca414b8296327a122cad10a522bd20a5c02900ea02243f085030822198c3db877b0f72239c83b84af0c2a2d548af91bd0256048c26985591e3636047898d9b0e0e277209bc14b04c6094c09b42218b2e092c4518b411741052e1d88a070692052c3ed4137876204dc3ed8342841b125c2fa8c56836b40341eb85f7050a16a2007c0d7043e0f5c00740899e0a022403a8a2b005205142878f09036a258c1df863f0a06198c3c28a5d0f6e176c0ae872b048a16a20dacf090a5a3b144e04145862606d2044c14500ea00a41d48fbf07160e84118868b11ce0224110829d050a0d6c1a780e4828b01d483b8a0b028a00a40da8a511dda1a142948a04836b285c2948a18828b14b434281451dda2942042c26511ce1d1203ac08500ea0d72042c0850cc2090c03a81b4810b08cc03ac5bb0b8602141c383690cc2090c2dd85c1010a01d4106440b8baa220c710826108160b6a1b4c08506d11dbe09c82d488d7091c2354085810a1dbc1ae425b84b613da1aec35d08291dbe330876f0486021411941b5805206d23b7c029010a06d633081b4869f17d430a424584e20d3a05cc0c50502091405c85a8825337845fe8afb18e21e7c6674085825200ec04247458f6605aa042c0850b8600a4608835d15e22fd46e68c671baa0a9c331919712951d062948bd486f309944244129810a170c2e08379111d0216094803b0252021412e8129010a0ebc2ea88f10f1e0b6c55384c0830b1d147534155a1ee3ddc225911e8203218414f40858252040401485c10f360f4404284110cc61ee48db8185048e1d042ed8fc517fe3b940aa47418b520a34147910d08963dba0c2c0290822198c3dc87390f3617543a085db1f8a33445ff8c75030a0ecc50647418baa221c16a865d954e16a20c2c02919a206145388e5d17fd02162e081290202175433080290446136c32c83d10f36141c1cd862f1dde197432285f90cc60b643db88610e560a741388f8506a20c6c04242bd9b5614cc6c7410182520204080828d0d160af44cd85fa857b04a485e85f704f60eac2ea825104be0af476d82d8820342f42fa827b0e820404264414580520c4a094c1451f1a0994094476992321452094c661028a090c7c6824702510c4e2958312874f228c50543138a5a2f3a0a2c283028a17042c780290f360c4c31786450f4a198c3dc87390e061f0c1d34703956233340648c1e8c5f2ec45f78bff13121dbc5ce43138c5e1704014879b0a0e0c4c3d287030f0a176c73e8cde8e072ac46668cc3195e307c1ce88a501910c4e014879b15222fec5f78bff17b62e7466f839d054e0c4c3fe87ce8c5f00a41e885c10f3619842c787690c8a1e9433187b722920e9c1ce862f07363bbc28a865909b6223487787030f872fb4084821113311c0e5588ccd054e307a1d3ccc302123182141c5c114a105160a281af00520e841c58702828b17040a2901b050505160a287c30c8a0eb42e086611e2a04ac3f0851509b613ac7dd81b1074e1f2e7e68dbc874f191433187b90e721b9c1d38ac88dcf1b9c63047c38052170478947c195fe2a941e28fc48f7f37346638bf515e21e7c6334163877e1e140b187ca8f4b33446f28aff18ea1e7e15388ea8ed31da45ff41638bd245143e186fd0f0a127475c903103de058a3c7c25d072223c43bf83408e070f5c32ec0d7050a4142326c0f71fed18be2e0817b0b1e00a48d787b90f6e46dc39c872b0cba18bc3cd8fc50f961da4381864d01091c0e4518f85062a3b444348e350e0607e48b990848ed32e745d88b2106d62a42317c3950c5d19762e185c1005219844988bfd15f60324638464d82122cf2317c8e710a6188444386198fc603422d3c4d10b4d181e59d8529166d02ae2b688e7015616122f8ced705310ed6441870480c30184342435d8a52148c67485c31a8d01862928ade805300a41ae83b5083e05ac77880610b6e14ee5b9852916b5018601483b5083e05ac030835d0aa10ed61ae806100520ed4778853a876b09941da453b8a7616dc5a6453b969e16ec5c1416b84ca05aa1aec0290a760d74778864d0cc61edc8a485b70b0e17c42d6c5290b5917c66b18d691a9e14e47a245879a7614a46c1457b8a5214b4533457194a614ac6a7435d8a76170c2db802906ba140c09d453b80c215c4014841f0af614ec82b862f0cc6161c2e6cd6b0a5237322c3c7b90f6e45243cf85690b9a3bf449e851918b515ee281857180c214ec2dd823f847e33ca29dc53b00c20e1a29dcef1005110b61328960876b0ed433b8960870f) (ReplayFast.packedGroup 6 0x1f921a7cf4b1e490cc61ff826c86530624620432791724a72130c9630a52257a061c5d704c2030c7578f6d0ade0534463431d947208445354313915a082c1f0425f84be3b3c6bf8cc285e71f9c18942ed81f6124210bc0f9042d0abe078837a835f0ea40d740e18aea038214cc11510ad057e076815e852b1944490428983ea152a136c44905e500260f78008842f07bc10b4267979614a45ec425f946625941088a64835f0e2c1bc81ae84ab213c0ba8323185104061c580a302a20954553810084b7081440a42578cb2224a12acbd704ba0a54430808b014a035c3c1424590c20b6a080c25d0202029211bc41d0fb508be31c84df09ba199c1a24107a2f208940818107064e0a720d8c52d1379024e0498163019905be1d890b482570c7c32d837d050e0dd40b78e030ccd049e0628667069103ce3468fc68107057448a8e3e80eb19bc31d811b024d018614284a91e3d012e1e4809310420c842108082803b012c03085b700520074015cbf10a522f4a00ec1b100ea107c7d88247044203cc81e866f0ada012c01488e7046e095427b801d025604f4194863b0c7a00ac76585291635088612281b180c2012c2de80291e25012e03a850f009504a678d8d4c809704a403085b70b7a06c4117804b08c22772025c6450cc61edc11085291a72356c5ac88ef11da012a110c6450cc61edc5b88927125636f46c0804b862a228c731804b025a0882117c50300e906c6094864500c216f403a88e7045e053c1d886630f721ce4189880509d6108420c87db07923eec37381b110823272117c0610b7a04a4528422d8bbe1daa110c72b02ba38fc1aa822f05da08b437f86930ad6135c34b412980ea04a4122841f1f62091c4518b54825301d403085b7048a107c12b853a80c301d428780610052096c03a850300c21914094855104be1734110825193c214a44e342218c8a198c3db872b062a05741aa82711146091c731812b0ef61ee48db825100c2088479684eb184613e431586350b36159c2d58dda84bf117c6c34221862a191403a815d06aa09c422d82988253239c03a822100c2053c12886630f721e4c1d88029100a0c4c275840f084210643aa824704ba1efc0948e131a890946030802904a2096e3a08bf484a3239c1108075083e0944030855104af398c451812b048e13ac31a858884a3053c04984eb04da096a122c07502d7107c0b5423784ce08da079ca0b044216dc03a80f30512107c0148fb10fbe0512111c52b14bd0886030884a841b239c3158fb309ed04e64f58989077e2692079c96900c301d4473806101e60ebc09c814f04ae108420c825d0ea904e60148061041a0dac079c20d00c2175403a80290cc2239c079827b0c4218541e1825f04a213dc287839b0272088409e84eb08b6209414e422180ea018407986210baa1984014820d04f60f0c128861511ce0f2c12f8f7f048e176c3fc8419003a04ac331835d0f720da48db83311e2d04e642a835681e701d4030820d0baa131426180f3217a1a2c94a813922aa43ec0134139a17a0eac2ea8139048a24b2079c061041a175415f860300ea00a433088e704460ecc11082af0786094427b81230a1e04f41cd87f90832117414e83ed08460b741e990ff221603cc7b7422380ea018410685d500521984473840b063a0d3c12f825109ee0e84338822306b6048c2bb865f02350e860308661005201d42ea820d063a0d3c12884c506af24b43b7434f8786265435882fb05a60a2c011872e863b018403a820d081613142ea80290cc2239c30988870cda0f0c122825f09ee0d6c09185770236140c32f420d80c2175410686210c2a0c741ab825d11e20d3c3bf83c903990d5e0308075041a188430a831d0bea175430d866d08ce09ec014866111ce0e8412f82510a1e0e6c1ab80b101c90d5e473850f0a060f442c78ee1039a0d6c1138cbf053a05dc2d085a30236390c008835686b7143c0a9803908320072106c0610baa01d426283cd041a01d403086610baa00a4473835b07660abc1dc83a104a213dc091813d0ff2106494a840c86b700a40308075098a198447383e71dc2104444385f706b5104626285d5063a19743b743e78baa0e844ca88870502126c0e6850f07360a7a1e9c79b0b66032a1e6c5d511e22a9c2d493090c1e2db21e5c5d500760984710870507861ac413d845905310f0e4ca86b105a90abe1d980b3055d0dae2ea83af06d623c21d0c93313290dae358825d0be10d761d08fc4869f24cc14c431d8baa0b6c16c82511b4509160118251213d04e61d585d502720c72065c9ab126d018603a80cb044201820cbc8e7032d08862e988e72116107c6be86351eae1f920cbc2650e6d052e0cb85351ccd0186065806104420da403a88e702960c4c78182450b660daa110c0cb00c201d41ae83a1079a0f0c8d78fc50f721edc2ed873922921cac1e982210e060d3c1e543d391ce053c40281230c290f36287807486bb032c030807511ce0d7418991af0f721ce411083cb079a1f042f18af8879b46bc3dc87390dce03243e543cb95ee31b40648dd8844300a42d982210d0a14a45774221a35e1ee439c91b704423bb40648b3086bb00a403a88e706ba0c4c294868516362e541e58bd086270e2c189414b86d200a40a585b3160e37bc66c879f18f50f0e014862f06ba16cc5d983e7173d))))) (q (q (q (ReplayFast.packedGroup 6 0x17fa0b6d1cd0f45052e0a58c5082c7192c33f85cf0fa1052e15c83c5213a3062095c01d09c637d466b8eb71809041e89e8422806b00d4083851114b1049e1738880820f00d442482650cc2143c141834c81c7154c0b64035806a0316286816e8177111c221912e80df0d648894035800e00d40698cd5033605e406e82270aaa01bc25288cd10d6227c30e88b280df1ffc29187fa806b00d45eb863304ba18e4316812b18fd00d6083801d006a0d0c31691b114b100d60a58263017613a40a5833704a6098c06284f704ca041c003822702c63c340ba8127036a00d428a91b10ca618a4368840d01c63c1a01ac03507a2007428284e1035e12944bb899d13f627a44fa89ef054e01ba0bac3d108e623242a1847b03961b520b1c14b04a6098c0628107003a058c0cd828f0c2a21541f081570b55058e01a800702c605540da416382e205d20a5c14b020d01be323806e82970d0431691b102dd041e0a5819b020e094c13180c5051e09940038ab301b200740b1815702e232fc1e8816d035e0c3a0b8c50514b1058e01a83d10b4e15540b1819d02db003c888414b820e094c13180c5006a001c113814b02da390c05d817082db041c132816d0c4e055c00286651f8d055e329815682db13a40838337000e09941298263029606d427b83d1044e05b40028505033a12940aa933913963e0489884452269067636a85270a563ed4515416d87c206720a5c0c5024f00d41f8410786820c844108127069213a4083819b04ea2acc190814b01ae05b20a5c8611556001c1e88105042632fc0a587bd032644420a5c2270daa052c0c9891a820f0d2400383f9020e06d61e88227061e12941e5412b8336218406b812a835f032c2da879a82e300441e8822703863894130416d85160a5a0b1c3f10aaa14020a5c79b0b7e0c3a083c4c702a902366b8852d14f5003e0a58192800f06bc1c5800f02e2097408083a90686001c046863902c613aa007c14f02021434007802914b1003e0b8825d075204041c5808d02da403400783a9071605b4612817104ba023419b826304a6040427b8106801f003c1dc81b50f420e9c0444231854e178c1704107844a0ef408380870da105b6118816c80c30184109416d846a0404286816c846b0e2c29b816e84630bcc080414b8462052c2d88ec70579052e0a58db30a66364a118c2310b621cfa118c14b1b9506760db863a82e30404179838b231218b440c816f803a29620b6c84b14b216dc1ba4101820218cc336816f07520e2c8c5834322ee0cf2080c38b020104ae2fc82d2820305bc08083a902e208c42cf8007046a0a3c8bb83cd02da022c21680d3025600120b8cfbf02de0ea40ce8170846308c40d7816f00a60ea40b8808b159e0342118c16f07520d248bb829705f203420b7c26904620e2c12e816e85470d6428e846484d308c41d4838b1fbe0c8c118838b0752053c39191cd1f75095e485905a84630e2c0db81010a0a095c1d4842d046200142cf810111ce04aa0c2c4e90309095e118838b02020ea40d782690692094c151825706f50a8e8bc83b901a1095e1d4834904c60a8c1a187db04ae0a142fe821284af0ea41a181af06460fc412b426984d20e2c19b829e84d304fc0a882a3035e0e2c08083a9068209a4129837a846306bc1d4868b07160fec08083bd22f208943be80d304620c7c41c83e1218108c61d4868b071608c21c6c9af137614d44d841e983d207ac23b91eb0955095e3168257255214020b8c7f1071904060808171071e106439144239a5e33d425b8d1282030e2c08042b3936e26b425b89b084eb09d40a882b2820306bc1d481010336040c1e6851486f70a74368842306f5104620889e1096a270220cc3a9103218b4274834285f30be41eb43d387a63d8a13bc17f20bd04060d78515020214dc13b4101835e14540808a5486f70ef4068435986b20dea062c7db0189104625984b9138d102e0c981fb09723fc21f6c8750a1603a47f343e787ce164c2ca912287cf435c2c890de87a7435c22490da879b0ea41c7868907f50e368bb834884ef0e14044419d871a1a2c1d4819d07f60fcc8da82a304ee317430a42778f8e0ee413b43cb90e625721dec0d704490e6e45f86db11963452001c03f007a000a1acc8630795095614e842307e508c61fd823107e5094614685aa84470e6c229844d1ee1066e70b808b02a20d220b8c1af0a2904060808fe107ca06bc1c2819b10c605c43718cfa82e30e3c12a906504a20d640b8822284a30ef4111d12b09e6448a0cdcd111a6226dc5e28cfd0b8e30ca080c1011fc20f941c28fe10d120e3c0d783a904aa206431683410686098c27483cd1c0a0fea0c9c19b0325040608082231b0d0406344838f07520fcc0d781011fc20e3c1c291ef035e09541e9825087c318dc2b98575018b03141a143d387c20574829905f085e0f4a1f0cba3180605a454b43d3a4c22c0a1e6c807079a17742ef8d9313e2057460343cda0ba110c82f43cb9a4634c21e1c4b31ad9064e6c38dd50a82064a0cdcfd90336064a1dec5570773038c1eb43a19caa449a0cec19d07f50e6e7bb8451222d0dee4008d2c86f3194c1c9866a86eb16b46a185231a9d0dae3c8879d02650da61e28e58816b458c05a84250ea90d7607a807a82c30ef40b0835286b721dc5044357840a0c7209ec14d027a) (ReplayFast.packedGroup 6 0xa5c1d1814480fb003c28a81b500fa02ec06680510169033643085150cae082c33540bb80fa145432b800f036a02ec0c580510376208a05dc515029e13ac02a80b581161f3408e407d8a2a3bac26380cc801f003c7758514801f003c28a86570cd619cc33a80bb050e131c0da807d016a13a410e414d83ee142a05ac5150cae19ac33a880d016901f626381b500fa13a411140cd82aa061205ac4c70aa608140d289250736064c0bc80b480fb089c2638553040a01f41cd8f792052060c85440bb851e091203ec553044e3a14749885f00fa234c4e5886706fd01f61d08f78801f0a1c28a8657036a131c33580bb051e2184007820b22ee0534274808b197e05d411084bb00fa0334151407d83c602844a0807d058239ea066c5b50b7e0e1a007c5150cae003c0dd818b00a21b841b987cd0115003e1138861051e131c1098553001e097c066839b218e3fa488c8333224d03360c685b50b7e03344424213844e218428a865700aa109c0458405197e2aac0c2800f1022097c2da88ac8177145410986570cd619d405d829e8447088c1194221a11a3f2c8518333214d087611181848427131c0aa823284171c3c85d400f801e42a2102c553098e01b44e5912683cb128c2ff41e3956225cc57641e1a29e0a5a0dac385005235520cbd0d7093243720c6d0272046110481241858aa60f941ac839b225505e60c984b5081505c620f80c50b0905ae16290ea82b3195c15440bb8cae141409f826f1a4e02ea0a4c65b0291055e339867707f5047608e8f7c829f195c31a86390e4d052e1258aee820f041c6e983c31a5d0526779811719b9026e04d809705b1051658587ea827f00cc192827f19b904f68db8739024d04de25884ea8257189c33c40c9875a0e5406441278266156c7f94113831a0fbc0f0405d80ba1ed40a941098a462222041c651010503ce033829881c703e458640cd87b2082a037c49d00dd032610e83fa818b18d409e84ea817700840a681e4817322a40f140b58972345425a8d568167052c187842f0195016602c87a281271a9c39940358f2e17ca002c0050126202c01a4007851e001c04540a581a6022a049c093044205c2049c005006a0294775865701260c7c09f814919ba02cc147850d098e061411940b3800a00d405289610cea2b2a052c2211aa9024e0028035236a19d45658092814702ec6f1409384422962042c46320d5008e011828a80db1044159404180820b5a003c7cd06e100161be8005000e099454f86370ba601b477f8196800f001c01a8393003a2edc0028391014602146eb8093054223c458940858146001c01a8393003a2edc0028391010a373c6348bf7126a37044f189390c960c6c0528af311e20a844a587350fa61cec39e86f90e7217a42f387110dd61f5c3a58e3f06a617448d483df02b2146432640a58636192c06482a70e761cf437c87350fa61c4437587d7060a0c042f38e3f06a617448d481590a323fda042c0350726007404240a3800e00d41c9801d194d024e64389fb182608442a29140811b05e47938c1c810b14a42918d4880df044c144404b9f6a32d2002c03507220e4c003800504ca00740258df713f233846078dfb0c96320c03784e31d6e2e043e782050e7229e406483b10d322c3a037cc83181e192c2b6803b161e032439d86f90e221f5c2f9913b174a15fc6cb404b800a05ac0028085006a0e4c00e808d000e00d41c9801d176e024c1c880a3009639643eb86fd0b7201ba051c01d192e16e466b4093800a099401a8393000e397c2b68fb1007619dc09b814f083a02e405a404b803a04ac47a804a80df26e45e3825b1491012e4f78c0504b629da002c00500de09741d7806d11ce012a037c007003a00d41c9806f05260ce41e88bb708e603ca037c007006a0e4c0028137012601b601a839302dd01866af8da8800b00d41c98005006a0184149829100da2c2c066406d806a0e4c1c88061052201b419d851509b61d0c2758055084d01b6003803507260e44030829305220f44410806d068e18e419085150e8600745db812700720154275406d90420f4402883350116034c06c84d11eaa1da2030c0350726001c346839107a201b41d883270fce22e428a8157003a2edc239867907461f242ec83c90efe029412e8035072202cc2608061007101b600380350726163c52c8a2b1e0a05140848a24806b01b401a83b10a2205ba036c0350cee19d4036806f018a028c309854d0da1031603680c501c606768d8862b09d5038e0628007006a0f441d880e3003a026404b80d3176e20ac1148e2482a3311414f40c5806a0ec406280350cea01b433b833f17120544045829e82db015404540a3855a186a037c06f006901b6036850d0145053e2128236826f007406d80dd02d9038e11784ea817731cc1538afc80db001c01a83b100da0994037819d07a2001428280e280df00741d8867506f22962036c0350cea028c037806d068901be01a867501460de41f2800707a204dc03784e9026e001c26383d1017504de01a800707620672051c035076205ba01ac0351fbe00d409b814f014504de3f3813682db17f40da40a3806a028c191802502d9053e0a78034836b026c1e8894d108622bc4ac8955176e36da0d7d0830aad066e276826c817702ec896844d226505e66358cc9076e2fe20bac0d701b2)) (q (ReplayFast.packedGroup 6 0x3f94867402f80263d8c0bd80092102010480b81c9021e011c86a803d005e0084045843f08ba436c86b80f907fe012402ad0d700d6123400487b10052015428487d921a628448654055a1ae437c1f38e010c0a1722024c009007a008404590d708ba436c24680f9087e011c86a9081202e07240fe90dd0abe05347ea875b039900f601e90170012011c70b90b7181643542be8173009a13b486b819707fe110c20b88ba808f116c828404180263d8c0bd800900a2045c045803d8a0605ca009c07303fa08f40cb90d70306405c21c811701e205ec0b984ed09d243543ee8043160a22ea004c0d3008218b401e909100123f5407e8f63008e071c009817b0306097480b831f00ae01f2009c0091faa03f47b18065219e004c86e803d212207bc13690db0abe123c020829901ce492c35686b30d6e1b1c36c8e0d04321d3c84083030f11011e867801321ba00f4848826d21b6157c2478299008e0aa437b404780123f5407f90cf01fa004c86e803d212207bc13690db0abe01040738217042a0f6c0bd90d306ce0972004c01321ba00f4848826d21b6157c247829901ce023c15084bd0ee61dc43bb92850d8e011c10b80a90002002486783010159011e0239017007a09d4848404784da436c00990dd007a42442af848f0532039c02281d1029a435402387bb0151011e13690db01b2015201ec04101b2035c3208fd5219e012401e86bd01ae03643208fd502063d8c13690db145e153c02390d4807b00f480b80d701b219047ea81031ec6004c86e8041053249fc351875702fe411c090820309da435c0fc835f01c500f600990dd146e42040fa804101ae03643208fd5011e040c7b1803d219e09b486d801321ba123c14c83ed05c60b7c86982f52195038e07190d8829b120c3dd883c81ff09b486d801321ba03fc848855f01fa039c823843906ca1bcc351814c8027004c65f4049857e0b1c16190b7219608ec15b4013843e435c00990d501fa3f54024826d21b6120c276875f0eb24a14134421f89da004c86a826d21b63d8c86b80430661004e13690db0026086e24690d6829b3d8c14c924a802713b4020826d21b6053427f90d7208e097c0098f6304c621f484891730d7e4204555821b043e439a009c25f21ae010414c826d01ce036406b8103219e42440f5801305ca0b7c86f90cb04820adc951827b0bf9097e12f81030566424212fcf6302fe097a0a6d0d3057a424486782e3055e3f540818f63007a023c14c80e709fe053482342bda1a613b414c80e703da433c17184ff21ae411c00982b382fa097a157c26d21b603f407f8f632122098e13190d6854309b424290da84d303f47ea810305424242020c26d21b6039c86b82691faa0abc08190cf2122010486a84830092182c0a78773250a0a82020c2691faa09b486d80d90082015623e804790a24362020d0cf04d23f5413690db21ae123414c80e7008242dc02386c10db2182c25f4041855e010475e8cbf08b6015427e84fb080a160c31d42af84d23f5486b8f63055e09b486d848d0532039c1598752857313b43af42b3807a1abc35b92850db202a429584bc855f01041348fd504da436c23e90d909063d9486a42a39eca4362150c0e71bba0a84054426984da436c02090d701fa3d8c07f9091197e098e27684ff055e411a11ed09104c63d8a020c04103f309b486d90dd0abe4244081829c8083437486b82b91faa0104848810301c60a8c86c40e382063d8c01e826d21b6123c14c87a704da436c06c848303f10106047806b04da436c14c804101c608e630590ce8083010413690db091e0a6486782df21960acc3ba877324fe4dc4942823921b2100423e835f05ee13cc84091eb208d08e613690db047a011c85b8239125908f624186f108064352020d0df0082433a0fcc85121a90106047806b04da436c247829901ce036475e82e50c120bb407187750ee61dc484886a3250a1c240168789020601040fc90d321023d8c1519047007a1d5c86c811f04d205ec24183f121aa0db4204823d0d950ae607e829c80833d8c02090b685670a641368fe521b50aa636c8fe485473d8c01e826d21b6123c14c8a6c854309d480b429984da0a2686d844721ad0a0e0cc904684ff112c86b4275838e072c65d908084db041414e426b83de07ac86e904709fe407a131c17b0872060c27f826284d340b4054426582361b22131c0df202d097e274901684bb42447b1843903060fe480b425b8592207c3894259860e20ba0c9c1930f59094e370837683d307a42a1417182e2090a128cdb10a4a359a100c0050b2d07fe10081ff0ecd08de59d8b77060e2a0a11acb3f12fa08445b940978a12025c1b1422f8c960d4483d91a8845315b432982508447084403182218a0a081a031c063073d08761e282e084270e5c040420b9f7a06a4044420799ce14a467d42059632092c54440a5803e02920fbc6fd0dea1be41b541e384d6096401c4003800601ea0d2c1811509064e18e820706ae331a0c6cf751ef214847a6418b87a2009a0bcc48b08f21d420a7c44107f903ee07d87a923c5052690b920309e612644c081a680b30b3c02c414582ea08aa059c3d108e602cc348411da1061df2066d083099d02ee06b9290816b01940358f7280fb06ec0a986e11121003e007851500fa02d45858148816b195c09f814f09d6) (q (ReplayFast.packedGroup 6 0x11c86f803d0d69011e24f860f0c1a1b740d5403d9ec6004c563402da1b6435c009800321aa01547b18a850d4603d40328047007a411c0169081012201f40fa80ea80fb123404e800925120b7407284a7022d00f6023803d0026000c86a80551ec62a143569217034e03aa01ec043202e042c086803c80ab06a400480171faa013c04590d7091a000c86a83ff00d610fc04e8043202e2a1c36681c721020244087807d018207d40f890dd00aa411a038c009009e010c80b90d5009a004c54386cd038e27b484040478006435400980710d5a2a140238f6280e313b400190d524061d7c86b404789da005c7ea800321aa004c02790d700d612343669081012201c403e904703ea13fc86e40178006010c74f80430006405c00b9081039e015c0b2802f835211740178514802f000c86a8043202e004c0169047021a499c86e90d7032e069c27986df0ec2110c45d4015834e13cc36f87611175000e0219017002600547ea801721ae05e486d805701de07440e7909121021ae47b183d300061ab40169047029203aa016c11f04050056021901700260024016805b150e071c0238f63007e005421f845721b603d403d86af0c22143c09a810d021e411c44b9080802b002400a90db093e132200ac0091442016c54384030d7615e40219017008e3d8c01f81c721ae0afc04e8013089203d403d86af0c221b0c09a810b002a078c12790b6808f016c0048a871442027422d86b9008e1aec84885110bae05c403c801d020e436a047c1c71649015e0478f6321b6010c80b804500260f4c02b408f811e436c0778043202e004c00486b9008e42440cc9047016a43640c7801701fd063e022883681ff436c2af80eba4ce4372074c2dd01c902d60f5847d0ac203aa047d0db0086405c022801321aa254441e8f630d7a49fc36981350086405c086810f208e42040cc88970572435a02bc48501fd00b60048b250026140c35d85070a0a090c2658056802f100c276809d0026002404780e9087e116c22b90d71ec602d486d80f50eae12343569203086a10ec00b83e7033a129c82384ff21ba00b448f40e981d2436c24f80790efa4242074c00901d2063c7b140e981de066c86b848d0086405c022840309da004c03d86ad240610d400b819d208e13fc86e80e9033e4242074c043202e07442af80e8833f13b420190d7033603bc0098043202e011403d848d0d5a480c21a8017033a411c27f90dd00d6023c04e8009032a067c25380e5005b1e8416e802d21a5067e86b848d00d6437c0098043202e0114077807b0d6e1b6435190cf05da213429f89ba833b004c43e9173034e45bc86e419b895a00241e9818f8a0e011a0b2c043202e42040e78f630026002486a895121b6127c26690d70fba0ffc3ab86ad2406059486f860d0c1e185a0bfc687036505ce82390d7041e227203cc49f001201e47b1845d099101e686b8043202e01e435686b324061b1c0b981c703a207047ea4173801205e486a86b521be09ac0b987f282f3127c00481d480f3010c03c901682e7004c17e90cf21a603dc484415389da13cc0a18897208d0536823810d034d050e27982828233071c0e640fb950a4b8c0bc40e981d2004c3ab80fb0d664374363888a815f07c40099217015e1c240cf81b905ba0f041a583cf21a5045e86f82e5219d03fe3ab80e9129103ee07c80130eae1abc9428e110545039e7b180130f3101c6278875e80af01b486d404380ae039c86d80fb01ce436c27490d501fa004c03881a3008501c607390db09d2435407e801300123114021cf6300862a1435786c500e2435a07ec44121ad015e02b84e921aa039c86d80130a1e140c24089bc80af039c86d84ed00ae03ec009850d0a1e00744e440fb89d2120486a4057a1ae13a486a80e721b6002422083ff00ae050c0c781a103460f1c82390911ec63f5402181a50906392c35740578026002475e89ad0a2a01b42418fd500ae0f1c2ce922081cf004c00484e901ce432486e82b50fba0e6c283838c81cf143c28180e38026154c4e590dc80270a7400990db02f60ab422e82b500a33aa4017c19d098d004e0178013212205ec0048224805f435c246806b005e12b4009909102f600240ed81d7202e42040288f6307a605fc01f90470456038c05690d507fe00fc0cd817b036a05da071c1f521ba13fc2a940ad87b23d8c07a80911d7a02b417890d3219e0b8c43a40ad80121e1c85b8a21059a433c45a90ca80a3435c035802f002642440568051208e013c0eb908103e20244246807c815b00bc0098059a122435c246806b219e075c840809103ba076c305805907d6434c0f982e301f5016614b8ebd00b101460098747212100be01790d50026010684886b9053900be226802e807b080c823402f9faa120c0778013212205ec00490cf0c16086c25f8773250a20f40e38224802705ec00480131ec600bc823817d202e011c02882b521ae435486d83ff0882001407c8041210202b47ea81cb007902b6017904702f605f480b80131ec60144004804721aa0ad486d90d707fe110400280f900824204048848d03d6019c03ec0092442433c14b860b01f60b2c43640418232054c0e381d91faa00f624183f4805f05ec01780131ec6002401e90db08ba414201ec89709da00240238f4121ae435486e819708861d7c2af927f0eea) (ReplayFast.packedGroup 6 0x8dc77c8b7a808b00745bc850d003a2de40228511159619b41c48859009d011600e8b79008601140ac8b1e808b2dec2cb801516ee00745bc80431fc208dc77c8b3a80872dcc00a8b77003a2de42dc8ff4802b165c0218b7322c200745bc86530d0e2a0c7758fe10732005458f4043a2c2165c00e8b7915063bac58f800916f5005659d803d002a14145b14041805231a42868041003a31a2020c043008a011c0ac8040808f00145969079008e3f8428885050099011e022804918cd01160228043800a2cb40238c690086011c6348c61185a3bac2df8c66809f141400740438a22010c7f0804e808f31842e08c2c808701040228c610086318a022c505008a011a020cc6318ce21bc2dc804118d1013e2829079009b31244cb8b9b18d602343b28c528093143461685b918c5011e2888996808b31242868c2d02f6174c3438eeb173605747058c63085e001459680450e423b7c61d8eeb0ba63194629847502ee0212022cc4917361cac3bd8083008a0e5c04640458aa631245cd815d02f631ac6248c530a8205dc83140438b6a01062868c2c807f14a44c9403d92f214a44bd4037848605ba017c64711f900b67c48c7d055a0a7a012c3bd13461b4200bc037004a09ba004c5690bc6002200ac5f31c723a62009c3bf11f90026153831b0439000e00b909100860054004800303220ab422e805080073d8c13f8043202e00fc016800321b2435c009807e801300b486b800321b2010c80b801321b60a241af87610d6e00247b1803f06b9002600481c700ae3f5400b90910512000c86c802d21ae0d7c3ac86110d7201c2004c017212200540048195044900b62768017212200540ca80e2802b005c8488009005a005427681a9044a08ac0e3802f009e45b402c90da805f005c84886b900863f540178056802b00b400a8043202e411c00190d921ae005c848803d06be010436b9371250a1d8c02390dd0a42420402481c70089012600b9091087e40440e14047a552011a022c1d71faa433c02280ed0151011e86b800321b210042499047002a00f41f3843c8083000c86c90d7208e005401e8401092610f40219017021a004c00481a70d7e2b1486e908121a6026428483e6807b010c80b810d000643642008493002600243ac875d26e245cc2368167034e1afc562834b21ba420486980990a122eb43ca402da08e435c00190d90086405c0098f63007e00b4024804706bd00b67b18015208e435c27684f321ba00b499c83d2805b010c80b803f0006436486b84010926004c99c90db01ea01ec35686b724061c0436c88c108da12fc2ee8fc121bd00560219017208e043400190d921ae124c009802d21b600f486a847f1faa01047b187dd002a437402684ed2671013602688bb008f1d743b091730d6e144c8424041802e2114848403d802e0102016c00321b2005c848847d08f23f5486a805b0d9e1b340e39081005a03d435c8f62805b07c42568043202e000c86c90d7092601ac00b9091012a004c35c8f6307a600fc03d80ad015e1ab200bc043202e004c004801703de00b486d803d01f2157c7ea806521aa2c940e382150de6338c86b814d00aa00b401e8fd521ae011c1e9819910c1011e00190d908021a8c93f802d21b603e402190170026033c02391051ec50196016803d1faa005c86d855f0006436424a81ef002611e407d8f63089a03e425e87770d8e046410a4055a1ae10fc032805521a9019600190d90802005c01690db0abe03e424a801308f203ec25e8f630eea011c93f80ce80ab10fc016803d1faa005c86d855f01f207bc009800908b6039c379808f042900b60219017005a435402680170006436400980652102043c0e4852100aa04d2032c02d008604da02aceb10631011e00b85310086054c2798143008d00b602a802d087e002426484a3022d015600b8055208e01940219017021a000c86c8495012a004c48890ce80cb13cc86b4055805a3dac024c27f1ec500b601680492102026402a80651ed63d8a032c00321b2005c24a81ef0086405c009800900ca00fc078807b0d5a1acc901870102b61b1c16e821501ca128c86f90d708020d7c46085330bca11ba02ac0170086405c009904700aa3d8c01f80f100f61ab40a490d680ab115c15681730a0e081a024c0170006436402190170026043c290836106323d8c37482ad19c6066482381a721ad00b60219017038e07445c38fd4802f435c00b802d088e436a016c02d21b9005e00b90dc807b010c80b81d100ad00b6004802d2191005e2a990d7000643640218017202d00b686b800321b2010c80b843f007a00b400bc4ed09fe0d7c00b9046807b10fc00190d921ae1004249806b0086405c009800908ae116c86d8f6301f200fc03d88e701ce1ab4901843707ce142486981ed05d21f64865402d8006436486b849300d60254009800921aa00b4250845d1ec603c457091a511ce0f9c356826b01d21c22016d0d50006436486d847901f2435c11c814f0eea49fc1558fc107cd005e8ba8d8880074d1400b9091005a436c07c8043202e004c86e81ef0abe074c86b86ef007a004c00190d50de61a8c5428f6324fe437400b909100861d7c0a981430292011e0249046807b000c07e90d4805b005c03c9090802f010c80b800321aa01340048ebd002e3f54016849f0efa133486b843f08ba)))) (q (q (ReplayFast.packedGroup 6 0x3bac58c8015062e2e4a00ac0d51dd600142888ed300062e9c15f80b51026081458c832d0e4245242828207177a32cc1ce4013802a004c409807d000a0d2c32380d50a223b4c0018b351dce0c5439091490e56141410389a106aa323c2c9876a802b004c4098005057e03542888ed301c63adc80e87cf042246dc773801481c7035400988130b6208fc34380e11aa1004e32380d5016a08fc2f080e3060e004a071c0d5016a08fc07186a90fae0da40728c1481c7035407180e501ce3b4c110831506960c3c71f40e78a220352072c0d501c21a24416812b075a08ca071c0d5000a038459a8689105a04ac1d6835a81c3001440b80e1106a19dc33780e3102619cc72b80e70a522ae407286770cde038c40980d51e6a08fc18380491df221c2073c0e50cee19cc33780e31026395c06a8f35047e33c455a83071df20122072c67701aa19bc07188131e6a08fc3398e57158634b418380e51cca30da072c04901c7038c0728ac301ce2f24773872124ca038464c8d2d1d3230da073c67301cd039607080e5191203940718ab5049633c474e8c2a81cf2b2c06a40e581c6038406a80e5047e3bac29485111da614141038ab9191e2ef4125895281cb0394294867301aa2b2c0718ab9060e092c14d882f1725039629480e1191d038e4388f0101ca038c675867701aa19bc513823f0a0a081c11685110fae3b4c37e82112272079a071c0e50af214a446a867701aa19bc513823f0656141410385111da6038c5de8389001d038e0ae80e281cb038441a40e39f7241ec62040e18cee0384071823f01aa3f841cb886307ca20b432a88470a22081c0708ed302ee39da071c10101aa3f841cb800304163b4a070c38501a90366002881681ab007440e40cf8776049a05cc3ad017103067c5906f030242ca05ac50d0ba61a1c705915080cb01945ab40939d6e1eac24e83bf062a1bf437a86a907ba0f7c772918d01ee07bc0494003872e000a057c7ef1dc902b612d9160800f18cc0038eac802f005c3e24019802e0062051c0171fed028600b80f2813f005c38d4093802e39d2048c0171221023e00b8e088117005c04f401b802e006a043c01723c5021600b830c8103005c8f2407b9eb62d7a039c1b30ce6397a038caaf12e22b7a029cd9b0a523502018c4c720c100b66a58da480470b0c16390be803f1a24714801f004600b43c082d2805b06a4081850d1c2d008e40c8627070a1a2400f81a91012268c04882f9052d007e1c285370d120eac368825504fa0a7200bc8e5122e1494474400382f60204001802300e6005c018801f0d4209bc491401782f6000c0118073010200b4491805300e217d42fb801680e703541568e80802f014c143865b002e09bc03d86e10aea094c0728abf041218ea038c7f701c209ba016c0030d1600b430981ad200201da016c00300461a2c2fa85f700ee186c08280e48047000c345829f053a39e414286a100ee315c30d85a30b4218640db817b10b61f1c6128e43075a06ec27382648007000c0da808880071a2c0118003052e117430d8615035a0bec0da83d68007000c011800902f60a3c345802d0c3618540d68601010e1e840da83b8805b00b404384c307ce43ec669900c805b30940688621110e130c87d4023800605ec00480231c2e035c06c81052181008e0bd8861010202b4001868b005a007403880a1014616d461a82a71a55002600e825080071a2c1ec860302f6198477585372362084c31e8655011202b4039808f10c205dc00480af062a008c0ae905920be414c7db82df00d60c2438c8e690e1602142ca84330006024c0af828f03fe410a042c2c300d60b7c18a85ef15762c042e28093088610ac15281ff02bd008e0bd8861015a081c0118ad9189a364471582a7088e110c87a82ad21e1008e103817b015a008c56e8aa1010a0f14045912318ba4432045c17b0b6a165456b8003051e00b2011c8611c5616442ca851d0006215417d8023011502be43080ad016a02bc5458b9717ba38ac153859501420a3c00140b590c22e7c6008a9317820a9c71580a1088e385c08290f4815f218405680af17862a542178e2a815f218405680af15122a6421785e3224616d442a8a911c2e00b2057ce2b085e211a004c59700122c6458a8b2314fa05a458e40098b2e00240ae905920be414c7db896b058610bc53f408f8a6e3bac04486a10d16023c22e861b0c2a06b41dc87a0815b12ec0f0400996ce2da45408009165501e603c8b5681571414054c01d1aa9001e00381b6812705740c3809306a9025606b8c0c81230b4436e408f81ae036426290c0810b2b742f18ada81070574769407fa2ee13aa03ec5b10b6a08fa03dc26f070604fa03cc13322c101d60028b5680e32b042da8afc80cb2d048b0405b9ce6371201fc03f22c101661c480050a0a143400740578422018a003c053000d015633b807480a319440b0404d8eda188c15840499026211c014c029071214142888f01159619cc7878385159a0124026803b030901362828207047e0aec0269161182a2a746188991045a0c1c18883e2809b195c11f8051009a2ae4556822312d9014668789b50446324a026c5df054e43e405583e4805300a440e40499dd6090c11940479dee003a022ce7f04f224b41da40438ca621fa00ac01516ee165c00e8b79008a2c7c0218fe11676) (q (ReplayFast.packedGroup 6 0x18c5ce40b7816e00aa05cc0b517de02de22b8044805700ac2868eeb098d02c628684c6813f115c263409b800a2cfa00ec989008a262a004c009008a0072009c4550025025e22080128123111c00940858892004a041c44f00250206229801280e3112c009406f889a004a035c44300250196228801280c312e40094055885e004a029c5bf0025000e0028002809f008402a4017877e1d2c00b83de8047013c0118fdd05823f8a011c02302d501462bd8a52809f42fc7e882c3218500d63288034809312cc009401d803a0182022c5b50025009e022866f075a0b5455382db00920a5c05b863107d2009c69484ea80930eb43368e2924ae0fda022c66d019219b433783ad008a0a3c04d829307e6172c05e83a50f4101160db83d9008a11cc013869100d60afc34782e3254a4a5478393450d36122425381bd010a182434f40458cda19bc15f83ad07b20fa405c828d022607a405882cb0d1e031c95780bd15ca025c34e80450c06185c04284950d29011606383d911c612240404033806621e2018cc9b0a5232b2016cee917b5006632b866a800f00640038c9c803302a42828019009e05ec07280a902ee01140808013005a2f846b9815d006212d40018da08063013c05480e502020e5c0018030805b00b42a9804f008a03940808013015212cc02880490a720e5c00184c7224d012607280a9002601247f085b90b0d0146072804f015204040288fe10006161c2d88d7a80a3039400980a9005a154c00c85390b6a01447f08be480a30064027817b015205dc791404f81521444029404b82aa004a022c0a90a0a144400c8bcd187234fc4df8d350b8e00b200cc0a9070a001c05483890cae46c465e80191972010e07280d48033001c054801902b232da00cc0a90af2001404185110081001e0028b55000e005628880a8800f0114003801900a60054108802d01520c5432583bf08361db41388505008635d2022c00700a2405400a400780a600541088007005a092c00d8f4b0af20cac04180a907b2010656583890a1a19b4743804e8033001c0298019002a0844016824b0d06010400d8c5b01523bac5cc404180320244054401980a60054108802d0152006418a83bf102a1db43a485052292161c72c80488033014405480cf17ca143406a4015802a01445f0802d000e00540548d9b016a36841838ef91b3d0056003824b005a00546d08259060e2f8414d8040802b001c029802d04960cac0548083038e458403283170e42452439592651dd600545f0400781560f64041806f076638b402280a9003201c40258053005a001c1088683188d012e029801900a2001c108802d00c6039400980a90b7e3bac62d401b862a0efc3524019800e3cfc0038053042200b429c89032029001e022802d00a60f640548d9b1ae6244c0038be100960c540ae8e3f0a1a19f42d7872d0e621aa43888013049209342a38549236e1b943eb874d23363adc1ef83dd025a00640a38183013e006c2148454800f01141ec808300de0ecc71680a9000e01c612383890766143402c866f048a06da003c0a90cae0f64041806f076638b4022850d0712001c02c406f805a0f6456f807101562b4c0318aa2808b014c2bc8051005a02a40228a8d15be0c541df876d00dd0116029857900a202a405a802d0bae038c18a83bf015614340bb8013098e01143b68f3e808b020c05580a9008a35cc0fd815d1cde4184334915681c701441a7406f8a0a2b4a029c9bf0a52275a028c0a900a601447758da680a3014c02880a9016a3ce4022c0a91b422b7c0228d9a80a70144029806f01ca004c0fd8603087e131c0168603015200ec1c483e5225216e42ef8dac80a3014409480e30026039628680a881c702a42dc815906e901460708da7005a02a40ac8daf00a20eec18b8db50ad208c2070ceeb01510366237848680df3f6c56f40158c960f143bc8015257e19fc037835281ab16e400940cf97c602d45f440918b7e14340094083916206fa028cc55016a316a024cd75016a35ea014c0f703de021a00ac649078a4662009c0d9002a03541c28835002604ec02483d900a2035400a8657071214440148007112a0162028c01501aa091c1c4881a8093005406a8049048e0e2440d809080932d048db874b002a03541c483d9082a195c28880291da6001c8d388e100b1005606a80911fc220d478080d5108e00540288a43000a2d5c745804880a303542828847002a00145ab83150106071c468809101c2081c00b91b7019e3b947718812802f0efc396874b0f9e463471f805107ba1eac75b82ef01ee151c00b40cf908e00540028b57010607f48db87391dce2ae41d980cf22c1020e00a8847077e0f7c3a68711000a2d5c62080d5015614440418206802b211c0738ed30422240c29c8015040d0246009813a80fb13bc04840139e02004c06c40158a0a0352009c01301aa00540f3807d016a204c2888ed3044215941e283150c8e162c3b2815d0e5a1aa42d791b70e72101c3eb85491dca1fb441f84d91c32092417585e3026101f600a81e7078a08fc1b487d10e22035428282070b1601262888ed2802b0354024823f06de004c024823f002a03543238eeb0a22084c13c8ed3174e0c3c2ed8b811c32104c0fe87cf142a0ecc09e401587aa0352009c015047e004c024c5b10091005600980d5000a) (ReplayFast.packedGroup 6 0x15405882b500be0ab4010806b20b9008600a805501620ad4072817d0041017e82f805f214902c60728013016e01bc05840b781ca0242058d05f222a4294274805f82fa409202ac0e51c8613a402f8a7280a3039402880b7016201540228bfe8163039405880ab018900d600884c7006a004a062c01100f63662058c0e500a202f405880451b1d02de0728051002a01144f5405580aa057482f405181ca0144029801513e101460288053180e02dc0558586816f02dc008407b80c2131c009405180720142029c0e500a5016618a83bf1fa611ac117405380a6031426380590026012403080cb17aa0c5404f83bf0156038c3b68d3c80b30014263807b0025014e00a80e500220164073805317dd039e06280e301ca02ac00385531a6e0574054906280b302ac0628bf513c2361c02c815d0136416a071c01501ca131c036801281bf004402dc05b0bc223ca02cc059077e2fd2068d11502da3dca067d121224619ec88640cd959e00ea065c035002102a62998541002100de01b80a88033006405440b5816a02a2039c0730151000e001811c8193000c58440c780060332062c17f0151030e0018144818306cc054408d8006023205ed1b1015102ee13c80a88173000c84140b38cae02a2058c655015102b60018ccc8063000c018409f8006329204dc00307a1025e0018cce8113000c4d240838006336a03fc003134d01de0018cca80c719ac054405d80062ac202cc003198d01460018cc8809f363c29a8d808097000c0d7403b800608aa009c0a90a2202ac0038013009e00ea009c0e5009602a4286805100b2004c81384e9222e01ac88f405981521414054800302f6225c02e8051214e3bd428680a510c205dc02c81df1dd605640c980d50625017605580de80a3000c0bd870e806b01846b74011800602a466480110d0e02d46e180451b96194c5658005073237445fc8b5713ca159c18a80ab1b16458401a84d5000d004600280111b86014c6ea40119e0a2d5c6ea893f00220314028805d15ea16246e882470159017649f80c280a3000c664893f060e030c57a40119baa03540088dca804b0e24054401f8c8e19242c3400381520e5c0014011815202d40084003804a01dc001880f003e02a2001c0a9004a144400182ad0a1a131c0548eeb00c5000e054838501523f8401284e900ee1434080851100ba000c010884b141604bc06a805080bb017405480250d72144403b83bd1fc21b42031c0a91fc2018a02ec0a90a22143403b80ab004a3f84274805d0c423ef202ec06d04c2017403f8055036101fe32189de80bb40ac7f681d12161009605480770a1a04042888385072e20b43158629004a01fc0ab80d10b0a13ac567805d02a101fe054851100ee0ef4416862b1fc20e5c1c2850d00fe1b42012c0a91fc20e5c1c280770a221a240128e2880ef02a41cb80a90d120eb41fd80a900ee020c344866b0c5613ac2868085a2ee021203bc0a9075a1a24335812b070a143405d8076810b02a4286804a810702a41cb80a90a1a0e1429b85110d12172c0b68089098e020c032c02700c9020e7b98009004d02060548011104d01e64ef89f10a72161a027c04f13aa2792027c541009d0196040911e80bf01ac0328f72809f14d44e6404d8152143405a84c6808301542a080c08077154c89340398a46001a019c08504ee4092015c18d010a448484385212239009e03880911eed008e04b80831ee500860109023204a01c40488f33204e04140b6402180d64092009d06102fa429a008c1590042239c272856d0ca61074212841f001214447f0803b044e203c282887f050200e4009863b0236048401186731cbe0f44114828f1c8601b4008910e804700ec329887f11ce12ec1408039024a15b4009811b1fc206cc1148291044e009c0118a0513fe27f45018a011066256a009c66f0025008601d8653083a10944738e8310fe3ecc106803909d200840928fbb0cee19d470540218ada194c850804f002719b470540098152002405a80b0801302a4015851100120e141c08040801300ac010804d0012239c00984d10c3e048c0194013815200ac01080090ca6169400280131901008e6108071004501361068008806f1444156402b8212001a010c0a908420024003851100423f8408e8109239a017a013ce6b00e223ea009c4a308e222f40c5896708d2009c82a87148013115c0098009006e02c2009c4570025005e29c83bf0099004e04f86870a0a02d4015834b095a103c0028511055a018c04d80b30026273c4f58139007a26944ee83150a7208bc7e982711141004e0098b3d16fe2d5c5b283bf1e3201540ae82950fa1004e3278315002600c46c08d8f077e084420d85932039004e02a801319a2370c4198c748027057418a80b91986249c1df8e8b1882005c14a8731236e1d34372807907be060c00940b982ba0c541a5879b086102ce2c38ddf1b762df44f38ccb0a720c540ae8a40813701142c3834b0166026c66c89f11b9602de4198c7a8137026c6628b5713be3a2c0ae8a670cfa17ec0a5409b8a7202dc18985630f1a1e2c8db91490f56269c04d87ed146902de29c834b0bf6032c1ce87cf0faa46dc3768563046a0c543b68ee712e902c620f84c6805702c4775802b0a220ab4031c397011100ae01585110172141405a80b717622ffc5ed89890422))) (q (ReplayFast.packedGroup 5 0x1ca43eb874b233604443d583df00fa0f7200cc72d0e2246dc39c874d015d00062f185e10bb60004005809701760172005c0b50105000618a85e10bda191c1df801900ce000400580bf10ba19f4388824f0e9a1bec0a083dc803317841df83150bd617b432380190b26463200cc6a90e221f5c3a6868107be00a41ee4013862a1f3c3e887d7236e1c4437e832f12523102001c0250005003e13982e502c500362b2800f0492093407b801304960efc18a864b003201a4006885d02c61cb42f085e30e1a1ebc18580a70e2e1c7c38e857d008a4dc436c855d0a2e14bc17f80d8803303dc00781ef062a021c0458e950d8e15743e787d1042a46dc3888328802707bc18a864b093a14f475b87cf0fa246dc3d78711233631040be80a10de60d92007c565077e0c543258fd30f5608bc2d7858112060924125824d0f9e09cc0f580f7236e466c0c480a10e320712001c003002639e40728013002a02ac0018005014a0064778800e802702ac00a80e5000603842638019002600742bc8003000a154c007800701320274052802a8033000c3368018803b007405a802101ca01ec072801d016a00d400f80210046039400e80b5009a004c024809f00ae25fa011c01d016a038a010c0e5003a02d41f280df224601c4048806b1ef6004c01b911a803f007405a8587003e010c6c3401f803e02d40728034803f161c01880b5003e03940108211004636542f18b81189d008e03085e10026031c04a81e5215500860728587016a03544e9401d81ca00744e7880313d6277429c8003000a154c023401d800602cc00e80bd0069007600e8003000a154c0038021001e3bdc054804e8043034c06d80dd014a241441d803b008100762c38dbb00ee377c4f3805718d9000e055801502ee0394001801d018219cc05a8080803b005400180b5003a008401180950da1008e0138013004601940684021803a035c368401d803a13b40108003016a385c0828175159e32fc0098035016e033a010c00300e603940198f0f0b1a0a7c00a8021052d00ce00a80e5000601cc33980630c52162405a84c7002600d403684e9013600cc05b805e803b000c05a801d018219cc040401d8156161c07280390039008614580d702d9007600180b501aa361a001c005002a000c01e80ab00a200744e789890112277429c8058803b001400a8003007a0394055805100a60074022807f00f20162001c01501ca01440298021019a000c0428033802602ac07280150172012c06480332182030c02a86b900de454a02ac92504ae19ec7bd4003802a03940014021802a039402a80b1056a0ab402f802100d6428a010c01501ca) (q (ReplayFast.packedGroup 4 0x3fe4000802f1c322e04724800f0fae07dc00640098156001c0188d8b17b23fe40028b571b0e00540098c851b09001e0728011013602ac00480070aa602a4898806b2269004603a801720f2026c0728011000e192426a80a90b0244dc340809109ea1f4200bc0ab0aa5005600a80ab0031002e055800b002a02ec2ed8017077e3adc00980198072273200bc0ab04cd002e00a80b50156002c4c28bd9005a08443418b968017005405a80ab077e005c4e78d810026469c3d5874b0016312a00bc3bf002a02ac00b87cf002646dc773896e802f005400b8567062a192c2c787ab0126189428b8006802f02ac5ee89d11b0a0efc0098725000d002e39c87910a36001a000c0010bc60802000c00101ca0112000c5e3000202b400085e10bc6002a000c5e30bc2163c00080b5002a00644f9801700b5006605a80ab1b29000600083150bc6006c8c6801918dd006e1df83150bd617b4323859900361cec39c91930e221d2c62083df0312007200dc6470bda17ac00080690b32006c00a8021007e252c00f82c11201008632385ed0bd60004034859900360efc2f180130f5631bc00fc3bf062a1fbc3a5913f000d006e18a832d003619f47e9882f0e4207bc18292650d2e0454277808f0422028c28f92bf0156312a00ec3bf062a1cec37c87392326) (ReplayFast.packedGroup 1 0x600e40468009015600140038031016a00046c5800b16ad000605580070b0e0014018916117b2362c5ab89571b02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37031 : (runProg 6 (evenMask 217) (s37031,get4 s37031 0) p37031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h88 h93 h99 h102 h106 h108 h109 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R Z7058 u28 28),(R u1 Z3 1)⟩,⟨Z764,Z4924,Z764,Z764⟩,⟨(R u1 Z1672 1),(R Z5499 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2877 u117 117) u127 127),Z5964,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z166 u20 20),Z4350,(R Z7322 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),Z5199,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1935 46),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6260,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4596 u112 112),(R (R (R Z7690 u28 28) u88 88) u99 99),(R u71 Z364 71)⟩,⟨Z1184,(R Z5303 u117 117),Z1184,Z1184⟩,⟨(R Z2241 u99 99),(R (R Z5680 u109 109) u112 112),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3501,Z6584,Z3501,Z3501⟩⟩,⟨⟨Z551,Z4800,Z551,Z551⟩,⟨Z1424,(R Z5408 u117 117),Z1424,Z1424⟩,⟨Z2593,(R Z5796 u112 112),Z2593,Z2593⟩,⟨Z3742,Z6853,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4092 u109 109),(R Z7128 u28 28),(R u65 Z21 65)⟩,⟨Z801,(R (R Z4968 u93 93) u102 102),Z801,Z801⟩,⟨(R u106 Z1753 106),(R Z5516 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z2945 57),Z6040,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z261,(R Z4400 u93 93),(R Z7444 u28 28),Z261⟩,⟨Z1023,(R Z5226 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5602 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3328,Z6332,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4644 u109 109),(R (R Z7751 u28 28) u99 99),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z5698 u117 117),Z2310,Z2310⟩,⟨Z3563,Z6713,Z3563,Z3563⟩⟩,⟨⟨(R u108 Z585 108),Z4826,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2652,(R (R Z5820 u109 109) u112 112),Z2652,Z2652⟩,⟨Z3806,(R Z6891 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,Z7203,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4994 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1819,Z1819⟩,⟨(R u57 Z3020 57),Z6112,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4454 u117 117),Z7506,(R u7 Z304 7)⟩,⟨Z1077,Z5256,Z1077,Z1077⟩,⟨Z2055,(R (R Z5631 u109 109) u127 127),Z2055,Z2055⟩,⟨Z3380,Z6420,Z3380,Z3380⟩⟩,⟨⟨Z478,Z4698,Z478,Z478⟩,⟨(R Z1336 u122 122),(R Z5348 u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2413,(R (R Z5726 u102 102) u109 109),Z2413,Z2413⟩,⟨Z3608,(R Z6754 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4852 u102 102) u112 112),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1564,Z5449,Z1564,Z1564⟩,⟨(R u52 Z2680 52),(R Z5841 u112 112),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3863,(R Z6921 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4300 u117 117),(R Z7252 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5029 u109 109) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,(R (R Z5566 u93 93) u112 112),Z1876,Z1876⟩,⟨Z3071,Z6188,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R Z4512 u127 127),Z7602,(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5286 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5650,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3432,(R Z6500 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z512,Z4742,Z512,Z512⟩,⟨Z1375,(R Z5382 u109 109),Z1375,Z1375⟩,⟨(R u46 Z2469 46),(R (R Z5742 u102 102) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3651,(R Z6795 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z701 u110 110),(R Z4886 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5481 u109 109) u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2830,(R Z5857 u117 117),Z2830,Z2830⟩,⟨Z3967,(R Z6983 u88 88),Z3967,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4038,Z7070,(R u1 Z7 1)⟩,⟨Z773,Z4940,Z773,Z773⟩,⟨(R u65 Z1703 65),(R Z5503 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2888,Z5980,Z2888,Z2888⟩⟩,⟨⟨(R u84 Z187 84),Z4358,(R Z7359 u28 28),(R u84 Z187 84)⟩,⟨Z958,Z5210,Z958,Z958⟩,⟨Z1977,(R Z5587 u102 102),Z1977,Z1977⟩,⟨(R u126 Z3303 126),Z6276,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z386 u88 88),Z4603,(R (R Z7713 u88 88) u99 99),(R Z386 u88 88)⟩,⟨(R Z1203 u20 20),(R Z5307 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2276 108),(R (R Z5686 u109 109) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3517,Z6620,Z3517,Z3517⟩⟩,⟨⟨Z573,Z4807,Z573,Z573⟩,⟨(R u84 Z1429 84),(R Z5413 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5800 u112 112),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3756,(R Z6864 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4114,(R Z7134 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z808 u79 79) u112 112),(R (R Z4978 u93 93) u127 127),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1767,(R (R Z5520 u93 93) u127 127),Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z6056,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R (R Z4408 u93 93) u117 117),(R Z7450 u28 28),Z269⟩,⟨Z1038,(R (R Z5231 u93 93) u117 117),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R (R Z5607 u102 102) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3339,Z6356,Z3339,Z3339⟩⟩,⟨⟨Z436,(R Z4650 u112 112),(R Z7762 u28 28),Z436⟩,⟨(R Z1282 u93 93),(R Z5328 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5702 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,Z6719,Z3570,Z3570⟩⟩,⟨⟨(R u108 Z590 108),Z4835,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1539 126),(R Z5432 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5826 u109 109),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3824,Z6895,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,Z7218,(R u1 Z42 1)⟩,⟨Z873,Z5000,Z873,Z873⟩,⟨Z1825,(R (R Z5552 u93 93) u112 112),Z1825,Z1825⟩,⟨(R u57 Z3030 57),(R Z6128 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4466 u127 127),(R Z7567 u88 88),(R u7 Z311 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5262 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5637 u112 112) u127 127),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3386,Z6440,Z3386,Z3386⟩⟩,⟨⟨(R u106 Z482 106),(R Z4707 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1340 u122 122),(R Z5355 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2420,(R (R Z5730 u102 102) u109 109),Z2420,Z2420⟩,⟨Z3614,Z6761,Z3614,Z3614⟩⟩,⟨⟨Z653,(R Z4857 u102 102),Z653,Z653⟩,⟨Z1571,(R Z5453 u127 127),Z1571,Z1571⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5845 u112 112),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3875,Z6934,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4316 u93 93),Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R (R Z5038 u112 112) u117 117),Z907,Z907⟩,⟨Z1888,(R (R Z5570 u93 93) u112 112),Z1888,Z1888⟩,⟨(R u108 Z3116 108),Z6204,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4527 u102 102) u112 112),(R Z7634 u88 88),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5290 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5655 u102 102) u109 109),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3445,(R Z6516 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z519,Z4748,Z519,Z519⟩,⟨Z1384,(R Z5389 u127 127),Z1384,Z1384⟩,⟨(R u57 Z2518 57),(R (R Z5746 u102 102) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z6815,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5485 u109 109),Z1638,Z1638⟩,⟨Z2840,(R Z5861 u127 127),Z2840,Z2840⟩,⟨Z3986,(R Z6998 u28 28),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4060,Z7079,(R u1 Z13 1)⟩,⟨Z777,(R Z4952 u93 93),Z777,Z777⟩,⟨Z1724,(R Z5507 u127 127),Z1724,Z1724⟩,⟨(R Z2925 u116 116),Z5996,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4368 u127 127),(R Z7413 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z5216,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),Z5592,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,Z6300,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z396 1),(R Z4620 u127 127),(R Z7738 u28 28),(R u1 Z396 1)⟩,⟨(R Z1208 u20 20),(R Z5311 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5690 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3524,(R Z6644 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z577,(R Z4814 u93 93),Z577,Z577⟩,⟨(R u84 Z1434 84),(R Z5418 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u52 Z2619 52),(R Z5807 u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3763,Z6882,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4199 u93 93),(R Z7178 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4984 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5528 u93 93) u117 117),Z1779,Z1779⟩,⟨(R u121 Z2959 121),Z6072,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R (R Z4418 u93 93) u127 127),(R Z7469 u99 99),Z287⟩,⟨Z1047,Z5241,Z1047,Z1047⟩,⟨Z2036,Z5622,Z2036,Z2036⟩,⟨Z3353,Z6380,Z3353,Z3353⟩⟩,⟨⟨Z454,(R (R Z4660 u112 112) u117 117),Z7773,Z454⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5335 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z5706 u127 127),Z2401,Z2401⟩,⟨Z3577,Z6733,Z3577,Z3577⟩⟩,⟨⟨Z599,(R Z4842 u112 112),Z599,Z599⟩,⟨(R u126 Z1545 126),Z5437,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2667 52),(R Z5830 u109 109),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3837,Z6901,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4272 u102 102),(R Z7227 u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5006 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1834 52),(R (R Z5558 u93 93) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z3034 57),Z6148,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4485 u112 112),(R (R Z7581 u88 88) u99 99),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z5267 u102 102) u127 127),Z1121,Z1121⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5642 u127 127),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3413,Z6460,Z3413,Z3413⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4719 u117 117) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1363 u28 28),Z5361,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z5734 u102 102) u112 112) u117 117),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3620,Z6780,Z3620,Z3620⟩⟩,⟨⟨Z663,(R Z4872 u117 117),Z663,Z663⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5458 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z5849 u112 112) u117 117) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,(R Z6952 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4328 u102 102),Z7295,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5574 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3199 126),Z6224,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4534 u102 102),(R Z7644 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5295 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R (R Z5659 u102 102) u117 117),Z2204,Z2204⟩,⟨Z3470,(R (R Z6544 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R Z540 u79 79),(R Z4776 u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1389,(R Z5397 u112 112),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z6840 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),(R Z4897 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u88 88),(R Z5489 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2849,Z5866,Z2849,Z2849⟩,⟨(R Z3996 u93 93),Z7038,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u93 93),Z7104,(R u1 Z17 1)⟩,⟨Z783,(R Z4959 u112 112),Z783,Z783⟩,⟨(R u106 Z1740 106),(R Z5512 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2929 u88 88) u116 116),Z6020,(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4390 u93 93) u109 109),Z7420,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5221 u127 127),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5597 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,Z6316,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4624 u109 109) u112 112),(R Z7745 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5315,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2297 46),(R Z5694 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3547,Z6672,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z581 108),(R Z4820 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1440 84),(R (R Z5423 u93 93) u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2626,(R Z5815 u127 127),Z2626,Z2626⟩,⟨Z3795,Z6887,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u109 109),(R Z7192 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z4988,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1789,Z1789⟩,⟨(R u121 Z2963 121),Z6092,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4434,(R Z7501 u88 88),(R Z296 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5251 u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2047,(R Z5627 u109 109),Z2047,Z2047⟩,⟨Z3372,Z6404,Z3372,Z3372⟩⟩,⟨⟨(R u106 Z470 106),(R Z4667 u112 112),(R Z7798 u99 99),(R u106 Z470 106)⟩,⟨Z1325,Z5343,Z1325,Z1325⟩,⟨Z2407,(R Z5719 u102 102),Z2407,Z2407⟩,⟨Z3591,Z6745,Z3591,Z3591⟩⟩,⟨⟨Z620,Z4847,Z620,Z620⟩,⟨Z1556,(R Z5443 u102 102),Z1556,Z1556⟩,⟨(R u52 Z2672 52),(R (R Z5836 u109 109) u127 127),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3859,Z6917,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u112 112),(R (R Z7238 u28 28) u88 88),(R u65 Z67 65)⟩,⟨Z897,(R Z5010 u102 102),Z897,Z897⟩,⟨Z1857,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1857,Z1857⟩,⟨(R u121 Z3058 121),Z6172,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R Z1126 u88 88),Z5280,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2099 57),(R Z5646 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,Z6476,Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z4732 u127 127),Z499,Z499⟩,⟨Z1369,(R Z5367 u102 102),Z1369,Z1369⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5738 u102 102),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3644,(R Z6786 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z683,(R Z4878 u109 109),Z683,Z683⟩,⟨Z1606,(R Z5474 u112 112),Z1606,Z1606⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5853 u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3915,(R Z6972 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4342 u112 112),(R Z7300 u99 99),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z5054,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5578 u93 93),Z1925,Z1925⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6244,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4550 u102 102) u127 127),(R Z7651 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5299 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u44 44),(R Z5672 u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3489,(R Z6568 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z545 u79 79),(R Z4788 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1393,(R Z5401 u112 112),Z1393,Z1393⟩,⟨Z2560,(R (R Z5792 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3696,(R Z6845 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u88 88),(R (R Z5493 u112 112) u127 127),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4014,Z7044,Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,Z7059,(R u1 Z4 1)⟩,⟨Z769,Z4928,Z769,Z769⟩,⟨(R u65 Z1692 65),Z5500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,Z5968,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z183 84),(R Z4354 u117 117),(R Z7332 u88 88),(R u84 Z183 84)⟩,⟨(R u84 Z948 84),(R Z5201 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1937,(R Z5584 u93 93),Z1937,Z1937⟩,⟨(R (R Z3235 u61 61) u64 64),Z6264,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4598,(R (R Z7692 u28 28) u88 88),(R u71 Z365 71)⟩,⟨Z1191,Z5304,Z1191,Z1191⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5682 u109 109),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3503,Z6592,Z3503,Z3503⟩⟩,⟨⟨Z557,Z4801,Z557,Z557⟩,⟨(R u84 Z1425 84),Z5409,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2596,(R Z5797 u112 112),Z2596,Z2596⟩,⟨Z3747,(R Z6856 u99 99),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4094 u112 112),(R Z7129 u28 28),(R u65 Z22 65)⟩,⟨(R Z805 u79 79),(R Z4970 u93 93),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1754,(R (R Z5517 u93 93) u117 117),Z1754,Z1754⟩,⟨(R u57 Z2947 57),Z6044,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z264,(R (R Z4405 u93 93) u117 117),(R Z7445 u28 28),Z264⟩,⟨Z1025,(R (R Z5227 u93 93) u109 109),Z1025,Z1025⟩,⟨(R u71 Z2013 71),(R Z5603 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3331,Z6340,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4646 u109 109) u127 127),(R (R Z7753 u28 28) u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5699,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3564,Z6715,Z3564,Z3564⟩⟩,⟨⟨(R u108 Z587 108),Z4829,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5428 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2657,(R (R Z5821 u109 109) u112 112),Z2657,Z2657⟩,⟨Z3818,Z6892,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R Z7205 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4995 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1821 52),(R (R Z5539 u93 93) u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3021 57),Z6116,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4455 u117 117),(R (R Z7515 u88 88) u99 99),(R u7 Z305 7)⟩,⟨Z1079,(R Z5257 u127 127),Z1079,Z1079⟩,⟨Z2062,(R Z5632 u112 112),Z2062,Z2062⟩,⟨Z3382,(R Z6424 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u106 Z479 106),Z4699,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1337 u122 122),Z5349,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2415,(R (R Z5727 u102 102) u109 109),Z2415,Z2415⟩,⟨Z3610,Z6755,Z3610,Z3610⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4853 u102 102),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1565,(R Z5450 u117 117),Z1565,Z1565⟩,⟨(R u52 Z2683 52),(R (R Z5842 u112 112) u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3864,(R Z6922 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z88,Z4304,(R Z7254 u28 28),Z88⟩,⟨(R u84 Z904 84),(R Z5031 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R (R Z5567 u93 93) u112 112),Z1879,Z1879⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6192 u88 88),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4518 u102 102),(R Z7613 u99 99),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5287 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5651 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3437,(R Z6504 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z514,(R Z4744 u112 112),Z514,Z514⟩,⟨Z1376,(R Z5383 u112 112),Z1376,Z1376⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5743 u102 102) u117 117),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3656,(R Z6808 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R Z702 u110 110),(R Z4887 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5482 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2836,(R Z5858 u117 117),Z2836,Z2836⟩,⟨(R Z3971 u127 127),(R (R Z6985 u88 88) u99 99),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R Z7072 u28 28),(R u1 Z10 1)⟩,⟨Z774,(R Z4941 u102 102),Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5504 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2897 52),Z5984,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z189,Z4360,(R Z7378 u99 99),Z189⟩,⟨Z969,Z5213,Z969,Z969⟩,⟨(R u7 Z1981 7),Z5589,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3305 126),Z6284,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z387,Z4610,(R Z7733 u28 28),Z387⟩,⟨(R Z1205 u20 20),(R Z5308 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2277 108),(R Z5687 u112 112),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3519,Z6628,Z3519,Z3519⟩⟩,⟨⟨Z574,Z4808,Z574,Z574⟩,⟨(R u84 Z1431 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2611 u122 122),(R (R Z5801 u112 112) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3758,(R Z6866 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R Z7153 u99 99),(R u65 Z26 65)⟩,⟨(R (R Z809 u79 79) u112 112),(R Z4980 u102 102),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1770,(R (R Z5521 u93 93) u102 102),Z1770,Z1770⟩,⟨(R u121 Z2956 121),(R Z6060 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4412 u93 93),(R Z7452 u28 28),Z270⟩,⟨Z1041,(R (R Z5234 u93 93) u127 127),Z1041,Z1041⟩,⟨(R Z2024 u99 99),(R Z5617 u109 109),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3341,(R Z6360 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z440,(R Z4651 u112 112),(R Z7767 u28 28),Z440⟩,⟨Z1288,(R Z5331 u93 93),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5703 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,(R Z6720 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u108 Z591 108),(R Z4837 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 Z1541 126),Z5434,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5827 u109 109) u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3830,Z6896,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,Z7219,(R u1 Z43 1)⟩,⟨Z882,(R Z5001 u127 127),Z882,Z882⟩,⟨(R u52 Z1828 52),(R Z5553 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3031 57),(R Z6132 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4468 u127 127),(R Z7568 u28 28),(R u7 Z314 7)⟩,⟨Z1108,(R Z5263 u102 102),Z1108,Z1108⟩,⟨(R Z2079 u102 102),Z5638,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3388,Z6448,Z3388,Z3388⟩⟩,⟨⟨Z483,(R Z4714 u117 117),Z483,Z483⟩,⟨Z1341,(R Z5356 u112 112),Z1341,Z1341⟩,⟨Z2423,(R (R (R Z5731 u102 102) u109 109) u127 127),Z2423,Z2423⟩,⟨Z3615,Z6764,Z3615,Z3615⟩⟩,⟨⟨Z654,(R Z4868 u109 109),Z654,Z654⟩,⟨Z1574,(R Z5455 u102 102),Z1574,Z1574⟩,⟨Z2735,(R (R Z5846 u112 112) u127 127),Z2735,Z2735⟩,⟨Z3880,(R Z6936 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4320,(R Z7272 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z5039 u112 112),Z909,Z909⟩,⟨Z1893,(R (R (R Z5571 u93 93) u112 112) u127 127),Z1893,Z1893⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6208 u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4528 u102 102) u112 112),(R (R Z7636 u88 88) u99 99),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5291 u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5656 u102 102) u112 112),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3446,(R Z6524 u88 88),Z3446,Z3446⟩⟩,⟨⟨Z522,(R Z4750 u127 127),Z522,Z522⟩,⟨Z1385,(R (R Z5390 u109 109) u112 112),Z1385,Z1385⟩,⟨(R u57 Z2524 57),(R (R Z5747 u102 102) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,(R Z6818 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z710 7),(R Z4893 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R Z5486 u109 109),Z1642,Z1642⟩,⟨Z2842,(R Z5863 u117 117),Z2842,Z2842⟩,⟨Z3990,(R Z7000 u28 28),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4062,Z7083,(R u1 Z14 1)⟩,⟨Z779,Z4953,Z779,Z779⟩,⟨(R Z1734 u42 42),(R Z5508 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z6004 u99 99),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4374 u93 93),Z7415,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z5217,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z5594 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z6304,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4621 u109 109) u112 112),(R Z7740 u28 28),(R u1 Z398 1)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨(R u108 Z2288 108),(R Z5691 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3530,(R Z6652 u99 99),Z3530,Z3530⟩⟩,⟨⟨Z578,(R (R Z4815 u93 93) u102 102),Z578,Z578⟩,⟨(R u84 Z1435 84),(R Z5419 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2620 52),(R Z5810 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3776,Z6884,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u93 93),Z7189,(R u65 Z31 65)⟩,⟨(R u1 Z819 1),Z4985,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,(R Z5529 u93 93),Z1782,Z1782⟩,⟨(R u121 Z2960 121),(R Z6076 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R (R Z4420 u93 93) u127 127),(R Z7471 u99 99),Z290⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨Z2041,(R Z5624 u127 127),Z2041,Z2041⟩,⟨Z3355,Z6384,Z3355,Z3355⟩⟩,⟨⟨Z461,(R Z4662 u112 112),(R Z7777 u99 99),Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5336 u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z5707 u127 127),Z2402,Z2402⟩,⟨Z3578,(R Z6738 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z605,Z4843,Z605,Z605⟩,⟨(R u126 Z1546 126),Z5438,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2668 52),(R (R Z5831 u109 109) u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3841,Z6902,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4278,(R Z7228 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z5007 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1837 52),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z3046 121),Z6152,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4486 u112 112),(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨(R Z1123 u88 88),(R Z5277 u109 109),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2083,(R Z5643 u117 117),Z2083,Z2083⟩,⟨Z3415,Z6464,Z3415,Z3415⟩⟩,⟨⟨Z487,(R (R Z4720 u117 117) u127 127),Z487,Z487⟩,⟨(R Z1364 u28 28),(R Z5362 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R Z5735 u102 102) u112 112),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,⟨Z3633,Z6781,Z3633,Z3633⟩⟩,⟨⟨(R u46 Z665 46),Z4873,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5459 u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2809 126),(R Z5850 u112 112),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3884,Z6959,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,Z4334,(R Z7296 u88 88),Z141⟩,⟨Z935,(R Z5047 u117 117),Z935,Z935⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5575 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z6232,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4535 u102 102),(R (R Z7645 u28 28) u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5296 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5660 u102 102),Z2207,Z2207⟩,⟨Z3471,(R Z6548 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z541 u79 79),Z4778,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1390,(R Z5398 u112 112),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R (R Z5789 u109 109) u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R (R Z6841 u28 28) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z719 7),(R Z4898 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u88 88),(R (R Z5490 u112 112) u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2850,(R Z5867 u127 127),Z2850,Z2850⟩,⟨Z3998,Z7040,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4080 u102 102),(R Z7107 u88 88),(R u1 Z18 1)⟩,⟨Z795,(R Z4965 u127 127),Z795,Z795⟩,⟨Z1741,(R (R Z5513 u93 93) u109 109),Z1741,Z1741⟩,⟨(R (R Z2930 u88 88) u116 116),Z6028,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),(R Z7424 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5222 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z5599 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3324,Z6320,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R Z4632 u109 109),(R Z7747 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5316 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2299 46),Z5695,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3548,Z6680,Z3548,Z3548⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4822 u93 93) u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1443,(R (R Z5424 u93 93) u112 112),Z1443,Z1443⟩,⟨Z2629,(R (R Z5817 u109 109) u112 112),Z2629,Z2629⟩,⟨Z3799,Z6888,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,(R Z4228 u112 112),(R Z7195 u99 99),Z35⟩,⟨(R u65 Z845 65),(R Z4990 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1790,Z1790⟩,⟨(R (R u121 Z2964 121) u122 122),Z6100,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4437 u109 109),(R Z7502 u28 28),(R Z298 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5253,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2048,(R (R Z5628 u109 109) u117 117),Z2048,Z2048⟩,⟨Z3373,(R Z6408 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z472,(R Z4668 u112 112),(R Z7831 u99 99),Z472⟩,⟨Z1326,(R Z5345 u112 112),Z1326,Z1326⟩,⟨Z2408,(R Z5720 u102 102),Z2408,Z2408⟩,⟨Z3593,Z6749,Z3593,Z3593⟩⟩,⟨⟨Z621,(R Z4848 u127 127),Z621,Z621⟩,⟨Z1557,Z5445,Z1557,Z1557⟩,⟨(R u52 Z2674 52),(R Z5838 u112 112),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3860,Z6918,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R Z7248 u28 28),(R u65 Z68 65)⟩,⟨Z899,(R (R Z5011 u102 102) u127 127),Z899,Z899⟩,⟨(R u108 Z1859 108),(R (R Z5563 u93 93) u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3059 121),Z6176,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4502,(R Z7592 u28 28),(R u71 Z325 71)⟩,⟨(R Z1128 u88 88),(R Z5281 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5647 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3427,Z6484,Z3427,Z3427⟩⟩,⟨⟨Z500,Z4734,Z500,Z500⟩,⟨Z1372,(R Z5368 u102 102),Z1372,Z1372⟩,⟨(R u46 Z2456 46),(R (R Z5739 u102 102) u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3645,Z6788,Z3645,Z3645⟩⟩,⟨⟨Z689,(R (R Z4882 u109 109) u127 127),Z689,Z689⟩,⟨Z1614,Z5475,Z1614,Z1614⟩,⟨Z2825,Z5854,Z2825,Z2825⟩,⟨(R Z3931 u102 102),Z6973,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨Z163,(R Z4343 u112 112),Z7308,Z163⟩,⟨Z943,(R Z5056 u127 127),Z943,Z943⟩,⟨(R u46 Z1926 46),(R (R Z5580 u93 93) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3231,Z6248,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),(R Z4590 u109 109),Z7654,(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2216 108),(R Z5673 u112 112),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3491,Z6572,Z3491,Z3491⟩⟩,⟨⟨Z546,(R Z4792 u112 112),Z546,Z546⟩,⟨Z1421,(R (R Z5402 u112 112) u127 127),Z1421,Z1421⟩,⟨(R u52 Z2564 52),(R Z5793 u109 109),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3716,(R Z6847 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z725 7),(R Z4903 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u88 88),(R Z5495 u117 117),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5872 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4020 u109 109),Z7050,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R Z7061 u99 99),(R u1 Z5 1)⟩,⟨Z770,(R Z4930 u112 112),Z770,Z770⟩,⟨(R u65 Z1694 65),Z5501,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2884 52),Z5972,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4355 u117 117),Z7334,(R u84 Z184 84)⟩,⟨(R u84 Z950 84),Z5203,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u46 Z1939 46),(R (R Z5585 u93 93) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z3237 u61 61),(R Z6268 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4600,(R (R Z7694 u28 28) u88 88),(R u71 Z367 71)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5683 u109 109) u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3505,Z6600,Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4804,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1427,(R Z5411 u127 127),Z1427,Z1427⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5798 u112 112) u117 117),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3752,Z6858,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4096 u112 112),(R (R Z7130 u28 28) u99 99),(R u65 Z23 65)⟩,⟨(R (R Z806 u79 79) u112 112),(R (R Z4971 u93 93) u109 109),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R u106 Z1758 106),(R Z5518 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6048,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4406 u93 93) u117 117),(R (R Z7446 u28 28) u99 99),Z267⟩,⟨Z1028,(R Z5229 u93 93),Z1028,Z1028⟩,⟨(R u71 Z2018 71),(R Z5605 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z6348,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4648 u109 109) u127 127),(R Z7756 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5323 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5700,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3566,Z6716,Z3566,Z3566⟩⟩,⟨⟨(R u108 Z588 108),Z4832,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5429 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R (R Z5822 u109 109) u112 112) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3821,Z6893,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4249 u127 127),(R Z7216 u88 88),(R u1 Z40 1)⟩,⟨Z859,Z4996,Z859,Z859⟩,⟨Z1822,(R (R Z5540 u93 93) u102 102),Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z6120,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4456 u117 117),(R Z7526 u28 28),(R u7 Z306 7)⟩,⟨Z1082,(R (R Z5260 u102 102) u109 109),Z1082,Z1082⟩,⟨Z2075,(R Z5633 u112 112),Z2075,Z2075⟩,⟨Z3384,Z6428,Z3384,Z3384⟩⟩,⟨⟨Z480,Z4702,Z480,Z480⟩,⟨(R Z1338 u122 122),(R Z5352 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2417,(R (R (R Z5728 u102 102) u109 109) u117 117),Z2417,Z2417⟩,⟨Z3611,(R Z6757 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4854 u102 102),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1566,Z5451,Z1566,Z1566⟩,⟨(R u52 (R Z2688 u20 20) 52),(R (R Z5843 u112 112) u117 117),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3866,Z6923,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4306,(R Z7256 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R Z5036 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1883,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1883,Z1883⟩,⟨(R u108 Z3103 108),(R Z6196 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4523 u102 102) u109 109),(R Z7615 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5652 u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3441,(R (R Z6508 u88 88) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z515,Z4745,Z515,Z515⟩,⟨Z1378,Z5384,Z1378,Z1378⟩,⟨(R u57 Z2509 57),(R Z5744 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z6811 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4888 u112 112) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,(R Z5483 u109 109),Z1633,Z1633⟩,⟨Z2838,(R (R Z5859 u117 117) u127 127),Z2838,Z2838⟩,⟨Z3974,(R (R Z6994 u28 28) u99 99),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4046 u127 127),Z7073,(R u1 Z11 1)⟩,⟨Z775,(R Z4945 u112 112),Z775,Z775⟩,⟨(R Z1706 u99 99),(R (R Z5505 u117 117) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2907,(R Z5988 u88 88),Z2907,Z2907⟩⟩,⟨⟨Z194,Z4362,(R Z7401 u28 28),Z194⟩,⟨(R u84 Z998 84),(R Z5214 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),(R Z5590 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3315 u112 112) u127 127),Z6292,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4614,(R (R Z7734 u28 28) u99 99),(R u1 Z389 1)⟩,⟨Z1206,(R (R Z5309 u117 117) u127 127),Z1206,Z1206⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5688 u112 112),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3521,(R Z6632 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z575,(R Z4812 u127 127),Z575,Z575⟩,⟨Z1432,Z5415,Z1432,Z1432⟩,⟨(R (R Z2612 u116 116) u122 122),Z5802,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3759,Z6869,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4120 u127 127),(R Z7155 u99 99),(R u65 Z27 65)⟩,⟨Z811,Z4982,Z811,Z811⟩,⟨Z1771,(R (R Z5525 u93 93) u112 112),Z1771,Z1771⟩,⟨(R u121 Z2957 121),(R Z6064 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z271,(R Z4414 u93 93),Z7458,Z271⟩,⟨Z1044,Z5235,Z1044,Z1044⟩,⟨Z2030,(R Z5618 u112 112),Z2030,Z2030⟩,⟨Z3351,(R Z6364 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z443,(R Z4654 u112 112),(R Z7769 u99 99),Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5333 u93 93) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5704 u117 117) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3574,(R Z6724 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u108 Z592 108),(R Z4838 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1542 126),(R Z5435 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z5828 u109 109) u117 117),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3833,Z6898,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4260 u93 93),(R Z7220 u99 99),(R u1 Z44 1)⟩,⟨Z884,(R (R Z5004 u102 102) u109 109),Z884,Z884⟩,⟨(R u52 Z1830 52),(R Z5554 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z3032 57),Z6136,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4470 u102 102),Z7572,(R u7 Z315 7)⟩,⟨Z1112,(R Z5265 u102 102),Z1112,Z1112⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5639 u117 117),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3390,(R Z6452 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u106 Z484 106),(R Z4716 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨Z2425,(R (R Z5732 u102 102) u112 112),Z2425,Z2425⟩,⟨Z3616,(R Z6769 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u46 Z656 46),(R Z4869 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1584,(R (R Z5456 u102 102) u109 109),Z1584,Z1584⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5847 u112 112) u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,Z6937,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4322,(R Z7273 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z5040 u112 112),Z910,Z910⟩,⟨Z1894,(R Z5572 u93 93),Z1894,Z1894⟩,⟨(R u126 Z3195 126),Z6212,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4529 u102 102),(R Z7637 u88 88),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5292 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z5657 u102 102),Z2189,Z2189⟩,⟨Z3447,(R Z6532 u88 88),Z3447,Z3447⟩⟩,⟨⟨Z529,Z4772,Z529,Z529⟩,⟨Z1386,(R Z5395 u109 109),Z1386,Z1386⟩,⟨(R u121 Z2535 121),(R Z5750 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R (R Z6832 u88 88) u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),Z4895,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R (R Z5487 u109 109) u127 127),Z1644,Z1644⟩,⟨Z2843,(R Z5864 u117 117),Z2843,Z2843⟩,⟨Z3992,(R Z7017 u99 99),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7095,(R u1 Z15 1)⟩,⟨Z780,Z4954,Z780,Z780⟩,⟨Z1735,(R Z5509 u93 93),Z1735,Z1735⟩,⟨(R (R Z2927 u88 88) u116 116),Z6008,(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4376 u93 93),(R Z7416 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5218 u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1992 7),Z5595,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,(R Z6308 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4622 u109 109) u112 112),(R (R Z7741 u28 28) u99 99),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5313 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z5692 u112 112) u127 127),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3545,Z6656,Z3545,Z3545⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4818 u93 93) u109 109),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1437 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u52 Z2623 52),(R Z5811 u117 117),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3783,Z6885,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,Z7190,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5530 u93 93),Z1787,Z1787⟩,⟨(R u121 Z2961 121),Z6080,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,Z4422,Z7489,Z294⟩,⟨(R Z1070 u93 93),(R Z5247 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2042,(R (R Z5625 u109 109) u112 112),Z2042,Z2042⟩,⟨Z3357,Z6392,Z3357,Z3357⟩⟩,⟨⟨(R Z462 u42 42),(R Z4665 u112 112),(R Z7779 u99 99),(R Z462 u42 42)⟩,⟨Z1317,Z5340,Z1317,Z1317⟩,⟨Z2404,(R (R Z5717 u102 102) u109 109),Z2404,Z2404⟩,⟨Z3579,(R Z6741 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z609,(R Z4845 u117 117),Z609,Z609⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R u52 Z2669 52),(R (R Z5832 u109 109) u117 117),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3854,Z6905,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4284 u109 109),Z7232,(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R Z5008 u102 102) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1840 u44 44),(R (R Z5560 u93 93) u109 109),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z3047 121),Z6160,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4488 u112 112),(R Z7589 u28 28),(R u71 Z319 71)⟩,⟨(R Z1124 u88 88),(R Z5278 u112 112),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2095 57),Z5644,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z6468 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z493,Z4724,Z493,Z493⟩,⟨(R Z1365 u28 28),(R (R Z5365 u102 102) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R Z5736 u102 102) u112 112),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,⟨Z3641,(R Z6783 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z679,(R Z4875 u127 127),Z679,Z679⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5461 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2813 126),(R (R Z5851 u112 112) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3885,(R Z6961 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z156,(R Z4340 u109 109),(R Z7297 u28 28),Z156⟩,⟨(R Z938 u20 20),Z5048,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5576 u93 93) u127 127),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z6236,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4540 u102 102) u117 117),(R Z7647 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5297 u112 112) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),(R Z5661 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3472,(R Z6552 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z543,Z4779,Z543,Z543⟩,⟨Z1391,(R (R Z5399 u112 112) u117 117),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z5790 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z6842 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),(R Z4899 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,(R Z5491 u112 112),Z1655,Z1655⟩,⟨Z2857,(R Z5868 u127 127),Z2857,Z2857⟩,⟨Z4002,Z7041,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,Z7109,(R u65 Z19 65)⟩,⟨Z796,(R Z4966 u93 93),Z796,Z796⟩,⟨(R u106 Z1746 106),(R (R Z5514 u93 93) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2939 57),Z6032,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4394 u93 93) u112 112),(R (R Z7434 u28 28) u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5223 u93 93),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u7 Z1997 7),(R (R Z5600 u102 102) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,(R Z6324 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4636 u109 109) u117 117),(R (R Z7748 u28 28) u99 99),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5318,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2304 46),Z5696,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3550,Z6688,Z3550,Z3550⟩⟩,⟨⟨Z583,(R Z4824 u93 93),Z583,Z583⟩,⟨Z1458,(R Z5425 u93 93),Z1458,Z1458⟩,⟨Z2632,(R (R Z5818 u109 109) u112 112),Z2632,Z2632⟩,⟨Z3800,Z6889,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,Z7196,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4991 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R (R Z5536 u93 93) u102 102),Z1791,Z1791⟩,⟨Z3018,Z6104,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R Z4442 u112 112),Z7503,(R u7 Z302 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5254 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2052,(R Z5629 u109 109),Z2052,Z2052⟩,⟨Z3375,(R Z6412 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4670 u112 112) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1328,Z5346,Z1328,Z1328⟩,⟨Z2409,(R Z5722 u102 102),Z2409,Z2409⟩,⟨Z3594,Z6751,Z3594,Z3594⟩⟩,⟨⟨Z623,(R Z4850 u102 102),Z623,Z623⟩,⟨Z1559,(R Z5447 u112 112),Z1559,Z1559⟩,⟨(R u52 Z2677 52),(R (R Z5839 u112 112) u117 117),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3861,Z6919,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4294,(R Z7249 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z5022 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1862 108),(R (R Z5564 u93 93) u109 109),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z3060 121),Z6180,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R Z7594 u28 28),(R u71 Z326 71)⟩,⟨Z1129,(R Z5284 u127 127),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5648 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3428,Z6492,Z3428,Z3428⟩⟩,⟨⟨Z503,Z4739,Z503,Z503⟩,⟨Z1373,(R (R Z5369 u102 102) u117 117),Z1373,Z1373⟩,⟨(R u46 Z2458 46),(R Z5740 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3647,Z6790,Z3647,Z3647⟩⟩,⟨⟨Z692,(R Z4883 u112 112),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5477 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2826,Z5855,Z2826,Z2826⟩,⟨(R Z3942 u109 109),(R Z6975 u99 99),(R Z3942 u109 109),(R Z3942 u109 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4344 u112 112),(R Z7309 u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),Z5193,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1928,(R (R Z5581 u93 93) u117 117),Z1928,Z1928⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6252 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4592 u109 109),Z7659,(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2221 108),Z5677,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3498,(R Z6576 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z547,Z4794,Z547,Z547⟩,⟨(R u84 Z1422 84),Z5403,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u52 Z2576 52),(R Z5794 u109 109),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3719,(R Z6849 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z758,Z4922,Z758,Z758⟩,⟨Z1659,Z5496,Z1659,Z1659⟩,⟨(R (R Z2875 u117 117) u127 127),Z5956,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4022 u112 112),Z7056,(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4036 u117 117),Z7069,(R u1 Z6 1)⟩,⟨Z771,Z4932,Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z5502 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2885 52),Z5976,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4356 u117 117),(R (R Z7355 u28 28) u99 99),(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z5207 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1947 u54 54),(R (R Z5586 u93 93) u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z3301 126),Z6272,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4602,(R (R Z7696 u28 28) u88 88),(R u71 Z369 71)⟩,⟨Z1197,(R Z5306 u127 127),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5684 u109 109),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3506,Z6612,Z3506,Z3506⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4806 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z5412 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5799 u112 112),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3754,(R Z6863 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4108 u117 117),(R Z7132 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z807 u79 79) u112 112),(R (R Z4972 u93 93) u112 112),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R Z1761 u102 102),(R Z5519 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2954 121),Z6052,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R (R Z4407 u93 93) u117 117),(R Z7448 u28 28),Z268⟩,⟨Z1032,(R Z5230 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z5606 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,Z6352,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4649 u112 112),(R Z7760 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5327 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5701 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3568,Z6717,Z3568,Z3568⟩⟩,⟨⟨Z589,Z4833,Z589,Z589⟩,⟨(R (R Z1472 u30 30) u61 61),Z5431,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R Z5825 u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,(R Z6894 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4252 u127 127),(R Z7217 u28 28),(R u1 Z41 1)⟩,⟨Z864,Z4999,Z864,Z864⟩,⟨(R u52 Z1824 52),(R (R Z5551 u93 93) u109 109),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z3029 57),Z6124,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4462,(R Z7528 u28 28),(R u7 Z308 7)⟩,⟨Z1088,(R (R Z5261 u102 102) u112 112),Z1088,Z1088⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5635 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3385,Z6432,Z3385,Z3385⟩⟩,⟨⟨(R u106 Z481 106),(R Z4706 u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1339 u122 122),Z5354,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2418,(R (R Z5729 u102 102) u109 109),Z2418,Z2418⟩,⟨Z3613,Z6759,Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z4856 u102 102),Z652,Z652⟩,⟨Z1569,Z5452,Z1569,Z1569⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5844 u112 112),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3868,(R Z6925 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4310 u127 127),(R Z7258 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5037 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,(R (R Z5569 u93 93) u112 112),Z1885,Z1885⟩,⟨(R u108 Z3107 108),Z6200,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z334,(R (R Z4524 u102 102) u109 109),(R (R Z7633 u28 28) u88 88),Z334⟩,⟨(R u7 Z1141 7),(R Z5289 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5654 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3443,(R Z6512 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z517,Z4746,Z517,Z517⟩,⟨Z1379,Z5385,Z1379,Z1379⟩,⟨(R u57 Z2512 57),(R Z5745 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z6813,Z3663,Z3663⟩⟩,⟨⟨(R Z704 u110 110),Z4889,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,(R (R Z5484 u109 109) u117 117),Z1635,Z1635⟩,⟨Z2839,Z5860,Z2839,Z2839⟩,⟨Z3976,(R Z6996 u28 28),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u127 127),(R Z7075 u99 99),(R u1 Z12 1)⟩,⟨Z776,(R Z4951 u127 127),Z776,Z776⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2912,(R Z5992 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),(R Z7412 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z5215 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z5591 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,Z6296,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u127 127),(R Z7736 u28 28),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),Z5310,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5689 u112 112) u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3522,(R Z6636 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u108 Z576 108),(R Z4813 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1433,(R Z5417 u127 127),Z1433,Z1433⟩,⟨Z2613,(R Z5806 u127 127),Z2613,Z2613⟩,⟨Z3762,Z6875,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4197 u93 93),Z7176,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4983 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5526 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2958 121),Z6068,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z272,(R Z4416 u93 93),Z7465,Z272⟩,⟨Z1046,(R Z5239 u109 109),Z1046,Z1046⟩,⟨Z2035,Z5619,Z2035,Z2035⟩,⟨Z3352,Z6368,Z3352,Z3352⟩⟩,⟨⟨Z452,(R Z4655 u112 112),Z7771,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5334 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5705,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3575,Z6732,Z3575,Z3575⟩⟩,⟨⟨Z593,(R Z4841 u109 109),Z593,Z593⟩,⟨(R u126 Z1544 126),(R Z5436 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2665 u99 99),(R Z5829 u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3835,Z6900,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4266,Z7224,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5005 u102 102) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5556 u93 93),Z1831,Z1831⟩,⟨(R u57 Z3033 57),(R Z6144 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4478,(R (R Z7578 u28 28) u88 88),(R u7 Z316 7)⟩,⟨Z1119,(R Z5266 u102 102),Z1119,Z1119⟩,⟨(R Z2081 u112 112),Z5640,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3412,(R Z6456 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4718 u117 117) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2427,(R (R Z5733 u102 102) u112 112),Z2427,Z2427⟩,⟨Z3619,(R Z6772 u99 99),Z3619,Z3619⟩⟩,⟨⟨Z657,Z4870,Z657,Z657⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5457 u102 102) u112 112),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5848 u112 112) u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R Z6939 u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4326 u102 102),(R Z7275 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R (R Z5041 u112 112) u127 127),Z915,Z915⟩,⟨Z1897,(R (R Z5573 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u126 Z3197 126),Z6216,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4531 u102 102),(R Z7643 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5293 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z5658 u102 102),Z2202,Z2202⟩,⟨Z3469,(R Z6536 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z535,Z4775,Z535,Z535⟩,⟨Z1388,(R (R Z5396 u109 109) u127 127),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R (R Z5751 u102 102) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z6839 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),Z4896,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,(R Z5488 u112 112),Z1651,Z1651⟩,⟨Z2848,(R (R Z5865 u117 117) u127 127),Z2848,Z2848⟩,⟨(R Z3994 u93 93),Z7037,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4066 u93 93),(R Z7097 u28 28),(R u1 Z16 1)⟩,⟨Z782,(R Z4955 u102 102),Z782,Z782⟩,⟨(R Z1736 u42 42),(R (R Z5510 u93 93) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2928 u88 88),Z6012,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4386 u93 93),Z7418,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5219,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1993 7),Z5596,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,(R Z6312 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4623 u109 109) u112 112),(R Z7743 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5314,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2296 46),Z5693,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3546,Z6664,Z3546,Z3546⟩⟩,⟨⟨Z580,(R (R Z4819 u93 93) u112 112),Z580,Z580⟩,⟨(R u84 Z1438 84),(R Z5422 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2625,Z5814,Z2625,Z2625⟩,⟨Z3789,Z6886,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4221 u109 109),(R Z7191 u88 88),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4987 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5531 u93 93) u127 127),Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z6084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4426 u102 102),(R Z7491 u28 28),(R Z295 u102 102)⟩,⟨(R Z1072 u117 117),(R Z5250 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R Z5626 u109 109),Z2044,Z2044⟩,⟨Z3359,Z6400,Z3359,Z3359⟩⟩,⟨⟨(R Z465 u42 42),(R Z4666 u112 112),Z7788,(R Z465 u42 42)⟩,⟨Z1322,(R Z5341 u102 102),Z1322,Z1322⟩,⟨Z2406,(R (R Z5718 u102 102) u112 112),Z2406,Z2406⟩,⟨Z3589,Z6743,Z3589,Z3589⟩⟩,⟨⟨Z615,Z4846,Z615,Z615⟩,⟨Z1554,Z5441,Z1554,Z1554⟩,⟨(R u52 Z2671 52),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3858,(R Z6907 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4286 u112 112),Z7235,(R u65 Z66 65)⟩,⟨Z895,(R Z5009 u102 102),Z895,Z895⟩,⟨(R u108 Z1855 108),(R (R Z5561 u93 93) u109 109),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z3048 121),Z6168,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R (R Z7590 u28 28) u99 99),(R u71 Z321 71)⟩,⟨(R Z1125 u88 88),Z5279,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u57 Z2097 57),Z5645,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,Z6472,Z3424,Z3424⟩⟩,⟨⟨Z497,(R Z4730 u127 127),Z497,Z497⟩,⟨(R Z1366 u28 28),(R (R Z5366 u102 102) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z5737 u102 102) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3642,Z6784,Z3642,Z3642⟩⟩,⟨⟨Z680,(R (R Z4876 u109 109) u112 112),Z680,Z680⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5463 u102 102) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R (R Z5852 u112 112) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,(R Z6971 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z159,(R Z4341 u112 112),Z7298,Z159⟩,⟨(R Z940 u20 20),Z5049,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3208 126),Z6240,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4546 u102 102),(R Z7649 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5298,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),(R (R Z5662 u102 102) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3475,(R Z6560 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z544 u79 79),Z4782,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1392,(R Z5400 u112 112),Z1392,Z1392⟩,⟨(R Z2556 u117 117),(R Z5791 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3692,(R Z6843 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4900 u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u88 88),(R Z5492 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2858,(R Z5869 u117 117),Z2858,Z2858⟩,⟨(R Z4006 u102 102),(R Z7043 u28 28),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R Z7119 u88 88),(R u65 Z20 65)⟩,⟨Z798,(R Z4967 u93 93),Z798,Z798⟩,⟨(R u106 Z1752 106),(R Z5515 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2941 57),Z6036,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R (R Z4396 u93 93) u112 112),(R (R Z7437 u88 88) u99 99),Z247⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5224 u93 93) u102 102),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z5601 u102 102) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z6328,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4640 u109 109),(R (R Z7749 u28 28) u99 99),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5320 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2308,(R Z5697 u127 127),Z2308,Z2308⟩,⟨Z3551,Z6708,Z3551,Z3551⟩⟩,⟨⟨Z584,(R (R Z4825 u93 93) u127 127),Z584,Z584⟩,⟨Z1461,(R Z5426 u93 93),Z1461,Z1461⟩,⟨Z2639,(R (R (R Z5819 u109 109) u112 112) u117 117),Z2639,Z2639⟩,⟨Z3803,(R Z6890 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u117 117),Z7199,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4993,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5537 u93 93) u102 102),Z1818,Z1818⟩,⟨(R u57 Z3019 57),Z6108,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4450,(R Z7505 u99 99),(R u7 Z303 7)⟩,⟨Z1076,Z5255,Z1076,Z1076⟩,⟨Z2053,(R Z5630 u109 109),Z2053,Z2053⟩,⟨Z3378,Z6416,Z3378,Z3378⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4672 u112 112) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,Z5347,Z1331,Z1331⟩,⟨Z2411,(R (R (R Z5725 u102 102) u109 109) u112 112),Z2411,Z2411⟩,⟨Z3596,Z6752,Z3596,Z3596⟩⟩,⟨⟨Z625,(R (R Z4851 u102 102) u109 109),Z625,Z625⟩,⟨Z1560,Z5448,Z1560,Z1560⟩,⟨(R u52 Z2678 52),(R Z5840 u112 112),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3862,Z6920,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u117 117),(R (R Z7250 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),Z5026,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z3069 u127 127),Z6184,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4510 u127 127),(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z5285 u109 109) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3430,(R (R Z6496 u28 28) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z509,(R Z4740 u102 102),Z509,Z509⟩,⟨Z1374,(R Z5370 u102 102),Z1374,Z1374⟩,⟨Z2463,(R Z5741 u102 102),Z2463,Z2463⟩,⟨Z3649,Z6794,Z3649,Z3649⟩⟩,⟨⟨(R Z700 u110 110),(R Z4884 u112 112),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5480 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2827,(R Z5856 u127 127),Z2827,Z2827⟩,⟨(R Z3947 u112 112),Z6976,(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4348,Z7320,(R Z165 u20 20)⟩,⟨(R u84 Z945 84),Z5196,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R (R Z5582 u93 93) u117 117),Z1931,Z1931⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6256 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4594 u112 112),(R (R Z7688 u28 28) u88 88),(R u71 Z362 71)⟩,⟨(R Z1177 u88 88),(R Z5302 u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2222 108),(R Z5679 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3500,Z6580,Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z4799 u93 93),Z548,Z548⟩,⟨Z1423,(R Z5407 u127 127),Z1423,Z1423⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5795 u109 109) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,Z6851,Z3722,Z3722⟩⟩,⟨⟨Z759,(R Z4923 u93 93),Z759,Z759⟩,⟨(R u1 Z1663 1),(R Z5498 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2876 u127 127),Z5960,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4024 u112 112),(R Z7057 u88 88),(R Z4024 u112 112),(R Z4024 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37031 ok37031)
