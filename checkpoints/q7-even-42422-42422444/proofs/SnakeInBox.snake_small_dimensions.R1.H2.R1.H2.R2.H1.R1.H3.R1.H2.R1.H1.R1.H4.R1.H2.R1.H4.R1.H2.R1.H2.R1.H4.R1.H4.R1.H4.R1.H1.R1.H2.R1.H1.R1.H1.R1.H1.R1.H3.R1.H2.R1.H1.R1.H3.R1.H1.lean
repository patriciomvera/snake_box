import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35927 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 7822284270745919422504) (lf 15100813471) (lf 15100813471)) (node (lf 6912860231) (lf 8634085150467459645526) (lf 6912860231) (lf 6912860231)) (node (lf 1053968771877191842) (lf 7674611223571009454092) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 106507) (lf 1080949679992307723) (lf 106507) (lf 106507)) (node (lf 2751782921) (lf 1035922480349102124) (lf 2751782921) (lf 2751782921)) (node (lf 8707800064226900869260) (lf 134705744773128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 909817289648767012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 105561169854475) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 128649974808628) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486509076) (lf 1103492970386636836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986798647)) (node (node (lf 10404098780955983101962) (lf 10469408796) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752076954) (lf 8486466149786613104704) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867162) (lf 134705745477726) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 123156577386536) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 128657491050586) (lf 5436399625) (lf 5436399625)) (node (lf 131407277777063) (lf 1071984264059142156) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479126669) (lf 954857684640038923) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 12214255668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 909804098797781004) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 1044953871946547238) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 1008923973335646294) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499315) (lf 8043645207327418089526) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 1103512761730449446) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 33537051025421) (lf 918820093944234012) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115691372719) (lf 105561170149440) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 127552476020744) (lf 53332690034775) (lf 53332690034775)) (lf 3473717))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 94566053478444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509478091) (lf 131949449314404) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 1071984264596013076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 117657073008692) (lf 385035) (lf 385035)) (node (lf 33538124898341) (lf 112156897542196) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461298487312) (lf 134705744871444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007735) (lf 1044943978355015748) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856606773254) (lf 1106020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 8634058111277509328950) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 1103489673596534846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293453)) (node (node (lf 990879889489035404) (lf 1053928082765594652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953567392) (lf 1008918473428697164) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926708908190) (lf 5903624713299868942348) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 8855301941074556616748) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 1103458883646619656) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 7453223284083444187168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 1053942377423388726) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 1035945568885194804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1103500666297057306) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1044957173300052048) (lf 2023603) (lf 2023603))) (node (node (lf 14563860629) (lf 774704901304713244) (lf 14563860629) (lf 14563860629)) (node (lf 4362526761) (lf 7896125303430559924288) (lf 4362526761) (lf 4362526761)) (node (lf 123709622509781) (lf 1103500669249847366) (lf 123709622509781) (lf 123709622509781)) (lf 3277083)) (node (node (lf 10671579287) (lf 981877083783725096) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1008922871475208276) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 7231817308207136849932) (lf 123709890896033) (lf 123709890896033)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 8486367057400671240232) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486173379) (lf 14362116182) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134604253569890156580) (lf 909804095509233676) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 3288670217) (lf 1080958476622889004) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 666609718919331852) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 1044943976207532068) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 1053954470104891403) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 1080990361923141684) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 1103503965503078436) (lf 121510330785941) (lf 121510330785941)) (lf 16577650871)) (node (node (lf 10537361555) (lf 819740902141902876) (lf 10537361555) (lf 10537361555)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 6051162634893771505672) (lf 15101305051) (lf 15101305051)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 131952670539816) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 15033204832) (lf 5973254153) (lf 5973254153)) (node (lf 131407143526599) (lf 8191075026037589147668) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 1053936877918584843) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204361732267) (lf 981890277923356724) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 134705744805900) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 8191264189316566958122) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46731190509573) (lf 117656804851798) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466515) (lf 864791192066850870) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 909820591472197674) (lf 119311441748167) (lf 119311441748167)) (lf 3350935)) (node (node (lf 10478020867438799962132) (lf 954848890963263516) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 864796144030826654) (lf 126456722931776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393488019486) (lf 8191237149027105013768) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 774711505958748292) (lf 8264961094718503436332) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410416439491) (lf 128658296356966) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638249640) (lf 1044939577221431318) (lf 15638249640) (lf 15638249640))) (node (node (lf 81605370723245044590002182) (lf 6711312395) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 112158239719476) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 134700241125398) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007699) (lf 8191327254005001420868) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546408279781031942) (lf 128651921129578) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1008906380142968886) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1103500668712976446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 4228128799) (lf 774711498374479912) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 13691027532) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 666609713886167052) (lf 53332690018385) (lf 53332690018385)) (lf 3162443))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 112161729380396) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 1103469878763061256) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 7305766425083811184672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 918839886428602432) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 14362001460) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1103486373048336416) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 1071984269562069086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805747849) (lf 7822194192156302082076) (lf 10805747849) (lf 10805747849)) (node (lf 8120705077) (lf 918839885153534016) (lf 8120705077) (lf 8120705077)) (node (lf 123159866687700) (lf 1103512763877933126) (lf 123159866687700) (lf 123159866687700)) (lf 3473693)) (node (node (lf 14966579351) (lf 1053934678895394856) (lf 14966579351) (lf 14966579351)) (node (lf 6778691653) (lf 116556286427220) (lf 6778691653) (lf 6778691653)) (node (lf 1013431976714698912) (lf 6272613637970259607564) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 7822338313941447966760) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1053959968602800214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13208400242012121219142) (lf 7674755338759085572108) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 1053934681110429736) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 954863182198259764) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 1044953871812329508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191848) (lf 128650914381876) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9003002018649834406084) (lf 134701314867238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007707)) (node (node (lf 14698111123) (lf 7896071240443822080028) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 119859653066816) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 7453223270889304653832) (lf 15101305045) (lf 15101305045)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3539307) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 128657893703776) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 7453250299084138692628) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 100059182432267) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 1053947873035026484) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 1103473178103300116) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074449) (lf 891820483057057840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312403) (lf 14630469643) (lf 10537312403) (lf 10537312403)) (node (lf 3557072917) (lf 112162400469046) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 134703328297008) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 88521223397525) (lf 117658213859356) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 131954281152576) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 8191246156226359771144) (lf 123710025195679) (lf 123710025195679)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 15704457322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575549514) (lf 7453232287984164061210) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1433745) (lf 9329115188) (lf 1433745) (lf 1433745)) (node (lf 11068316684945203691532) (lf 116554944118836) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080987069898670284) (lf 1103496267982045206) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 679987) (lf 8191291226307494019142) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 983051) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220161190) (lf 100063612010550) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 1103496271069052996) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 6375596059) (lf 8043555127638289121320) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1053954471044661324) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7453151215494289850380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342667))) (node (node (node (lf 1630343) (lf 85770967089180) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 963864886311043116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713566560397) (lf 134699301601288) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 1044949473497317408) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957261) (lf 1008911876090232843) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1103500666699710496) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 87970997764232) (lf 94568469331996) (lf 87970997764232) (lf 87970997764232)) (node (lf 1405189058061565992) (lf 954868680830386240) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 12765696389844703002650) (lf 1103500669920936016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244321)) (node (node (lf 53330676293661) (lf 7084369471799921393704) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1053958869091172436) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7305649320498383061004) (lf 6913040483) (lf 6913040483)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 954855486690852904) (lf 1335331) (lf 1335331)) (node (lf 5436399685) (lf 123159932829786) (lf 5436399685) (lf 5436399685)) (node (lf 128108608643271) (lf 1044949472155140108) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017446539126980612) (lf 94567328546860) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 100062269456436) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989319) (lf 1103486371706159116) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 127554489286694) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 1053958868151468043) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 983092) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1103492970520854566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007261)) (node (node (lf 18143888236557) (lf 8633941003393546321948) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1008911877701107776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832803997) (lf 882780298319101960) (lf 14832803997) (lf 14832803997)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 94564711301164) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233316286277107722) (lf 126451891093604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870068535266394278) (lf 8191291198819703324692) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 112159514787892) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 954875276826345524) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1103490770289606676) (lf 6510223437) (lf 6510223437)) (node (lf 132507124990160) (lf 130857453862960) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295408773) (lf 128649974808587) (lf 14295408773) (lf 14295408773)) (node (lf 4228309031) (lf 954863184614424630) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 134704670638128) (lf 122609976533143) (lf 122609976533143)) (lf 3293449)) (node (node (lf 720662262378037388) (lf 1035913683048103964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779502624) (lf 116561923440716) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610245099679) (lf 1044949471886704648) (lf 122610245099679) (lf 122610245099679)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 8265006130714777223212) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 134700912828448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245347) (lf 7674611231267590848538) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695883) (lf 1138740) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 116556286296116) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 134700509560858) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007251) (lf 1071984267951456326) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 7084306414808068325404) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 128655075131446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 127556503167044) (lf 6510288981) (lf 6510288981)) (lf 3293463)) (node (node (lf 10805829787) (lf 864783491727261736) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 8265105231896812109908) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 1044916486805815308) (lf 123710025212113) (lf 123710025212113)) (lf 3457357))) (node (node (node (lf 11342520453) (lf 954848888546885643) (lf 11342520453) (lf 11342520453)) (node (lf 2751782949) (lf 1008900882584829996) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 1103492968507588616) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 7453232293481722200100) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 105562445217856) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 1080987063388209204) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 134701180649508) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 118757994446984) (lf 85768618278940) (lf 118757994446984) (lf 118757994446984)) (node (lf 12819194011) (lf 954868682172563520) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 1103512764549021776) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 10625756967207516209168) (lf 819747497869492264) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561454579844) (lf 14228062292) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007363) (lf 7453232280287582666764) (lf 15504007363) (lf 15504007363)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 7896071247040891846696) (lf 10805813393) (lf 10805813393)) (node (lf 6912925767) (lf 1008923972329013334) (lf 6912925767) (lf 6912925767)) (node (lf 55531981545509) (lf 7969759128750899150860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 221195) (lf 85770967646236) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1103512759717183496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666798638) (lf 972867685371478052) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14026940557) (lf 12886007872) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 131948912345140) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237843) (lf 1103496268921569316) (lf 121510599237843) (lf 121510599237843)) (lf 7986667575)) (node (node (lf 10404368998033136959498) (lf 7527091322972686172188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11946770586) (lf 8634040102376557953088) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253801626) (lf 1103512765488545886) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247))) (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 92367030616104) (lf 11476967587) (lf 11476967587)) (node (lf 5973270537) (lf 131956025983066) (lf 5973270537) (lf 5973270537)) (node (lf 135805324288199) (lf 7231817312605183361044) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 981879282806915083) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 918839882200645684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1103496267310956556) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 972870983906361386) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 117654455762955) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 864791190724673590) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 134701583302698) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 18143888187405) (lf 112160655638556) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 12885721152) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034767) (lf 7305793433487435923464) (lf 53332690034767) (lf 53332690034767)) (lf 3506485))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552483) (lf 11543150636) (lf 95119098552483) (lf 95119098552483)) (node (lf 120410282221763) (lf 16107044964) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404841) (lf 7231862349700968775702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 385055) (lf 123154362794036) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1035940071326974004) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1103512760522489876) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7969930296323065118788) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 819211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 981884782378696758) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1103490773108179006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 1302559) (lf 128653330300956) (lf 1302559) (lf 1302559)) (node (lf 1581216) (lf 1008918474770874444) (lf 1581216) (lf 1581216)) (node (lf 1008928926440472734) (lf 6051198665889813790732) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342663))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 864785694508711980) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495239061920104516) (lf 1103463281693196296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 7453232291282698944544) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 100064618807350) (lf 1695903) (lf 1695903)) (node (lf 129753983254668) (lf 1053959967663112244) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107619411) (lf 1103472079396962336) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1071984268622544976) (lf 1859795) (lf 1859795))) (node (node (lf 10805764233) (lf 6715389547731715719196) (lf 10805764233) (lf 10805764233)) (node (lf 8120705079) (lf 8043699256020504772672) (lf 8120705079) (lf 8120705079)) (node (lf 14564384981) (lf 1103503967784779846) (lf 14564384981) (lf 14564384981)) (lf 3293467)) (node (node (lf 12819095707) (lf 1008898681950601256) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 1008922872817385556) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 7305604284502109274124) (lf 123709622460577) (lf 123709622460577)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 8633941009990616088616) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023044291) (lf 8634112172065223917654) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603345245796859940) (lf 972854491231944716) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1269899) (lf 774711497837576203) (lf 1269899) (lf 1269899)) (node (lf 92919941079177) (lf 11543707692) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 1103464381473275916) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 7969903257133114802212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936836693155217544) (lf 112159515148364) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62125695672361) (lf 126451891093556) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 134705745002532) (lf 121510599237829) (lf 121510599237829)) (lf 135805122822326)) (node (node (lf 14698127515) (lf 100066027552796) (lf 14698127515) (lf 14698127515)) (node (lf 4362575901) (lf 8486484164185122619456) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 6272523563778688778248) (lf 14832853205) (lf 14832853205)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 11275272232) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 1035951067651424352) (lf 5973352457) (lf 5973352457)) (node (lf 131407143526567) (lf 7453223277486374420500) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 1080958476085461003) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 1008911876090232884) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 1103512759985618956) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 1044953872214982698) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46732801187861) (lf 14362001419) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 105565330604086) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 1103496269324222506) (lf 122610110881991) (lf 122610110881991)) (lf 3416479)) (node (node (lf 10478020867438799962124) (lf 116558702215196) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581121) (lf 1053947873974894656) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 1044942874816839688) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162431))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 92370051022980) (lf 819749696892747820) (lf 92370051022980) (lf 92370051022980)) (node (lf 129206509461699) (lf 1080990362460094566) (lf 129206509461699) (lf 129206509461699)) (node (lf 16108036264) (lf 1071984264730230806) (lf 16108036264) (lf 16108036264))) (node (node (lf 1187979) (lf 128651921014836) (lf 1187979) (lf 1187979)) (node (lf 33538124849165) (lf 13690830900) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1103486372377247766) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007667) (lf 1044953873959813188) (lf 1007667) (lf 1007667))) (node (node (lf 12282159251) (lf 15704580202) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 123157516910646) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 134705745215550) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 6375612447) (lf 7084324435803647606824) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 8634112166567665778764) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (lf 3195211))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 954857685714108460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082885) (lf 1103472077786349576) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 7674728328156437577760) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 954868683447631936) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 119853479051316) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1103489671583268896) (lf 14295916691) (lf 14295916691)) (lf 2007157)) (node (node (lf 14563942549) (lf 774704904525938716) (lf 14563942549) (lf 14563942549)) (node (lf 8120606761) (lf 112163071557696) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 1103496271471706186) (lf 1794139) (lf 1794139)) (lf 3490077)) (node (node (lf 14966841503) (lf 1080956277062271016) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 14227898452) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 7231844329804901122060) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 15101075617) (lf 918826691014000680) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 128657222615126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13208400242012121219110) (lf 1044946173620207628) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42334217805837) (lf 11274616843) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919873962120) (lf 963870381587218484) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302214727) (lf 738667312957390860) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994831) (lf 8781623046772594769956) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 116557293060180) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 15704342580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406036) (lf 1103486373450989606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007677)) (node (node (lf 8043492070650799079562) (lf 8265006121918684200988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1008911876358930496) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 7453232278088559411208) (lf 15101305037) (lf 15101305037)) (lf 3506477))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 963864884029063212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1080987063925211232) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 7969876226739257507860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 105557411659783) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15772016811) (lf 1080969471201902644) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 134700106907668) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 936856480001851440) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408787) (lf 123152013983755) (lf 14295408787) (lf 14295408787)) (node (lf 33538661720085) (lf 8265096208204882935862) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 134703462531120) (lf 122609976631495) (lf 122609976631495)) (lf 3211529)) (node (node (lf 88521223397517) (lf 119857237147676) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362575921) (lf 12885884992) (lf 4362575921) (lf 4362575921)) (node (lf 123710025162959) (lf 1044943974328483848) (lf 123710025162959) (lf 123710025162959)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 7822284272944942678060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 16107110512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355992209000575549482) (lf 7231889373497756303386) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1695889) (lf 425991) (lf 1695889) (lf 1695889)) (node (lf 11068316686594672459788) (lf 1035944469373550644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1008921229322190992) (lf 1103500666028621846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 1044949476047454278) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 1138808) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 12214632502) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 1103500669115629636) (lf 6510288983) (lf 6510288983)) (lf 3211543)) (node (node (lf 4228112407) (lf 774711502937882664) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 128656551526476) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 7674512144379207122956) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375437))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1103486371437723656) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726061) (lf 1044953871543894048) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731785) (lf 1008911878976176192) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 123152013983796) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 134705744969760) (lf 14698569923) (lf 14698569923)) (lf 958517)) (node (node (lf 972865490509791368) (lf 864776894657495068) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405189058732671016) (lf 8486457142587358347328) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 12765696389844702937114) (lf 1103503968455868496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277089)) (node (node (lf 10625612834976808796176) (lf 7822239234749645635624) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561924366530) (lf 128657088397396) (lf 116561924366530) (lf 116561924366530)) (node (lf 7181475939) (lf 7453223273088327909388) (lf 7181475939) (lf 7181475939)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 954855488033030184) (lf 2617548835) (lf 2617548835)) (node (lf 5973270597) (lf 14630551642) (lf 5973270597) (lf 5973270597)) (node (lf 128108608643239) (lf 8191327223218675843084) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 86321394720901) (lf 864785690750451723) (lf 86321394720901) (lf 86321394720901)) (node (lf 127554691580040) (lf 1035927976698888244) (lf 127554691580040) (lf 127554691580040)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 7453340380972290916390) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 116557293224020) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1103496269055787046) (lf 1761367) (lf 1761367)) (lf 1941725)) (node (node (lf 33537319477275) (lf 864776898415689756) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 891787497708060680) (lf 14832738461) (lf 14832738461)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 1035922479140732972) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 15435874404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8781695141208057757862) (lf 1044949472692011028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 116557292929076) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 963882476215304244) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 1103496267847827476) (lf 7583965261) (lf 7583965261)) (node (lf 132507124957392) (lf 7674737355146901635140) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108525670533) (lf 131948912345099) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 116560447045686) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068439) (lf 134705073340464) (lf 135804653068439) (lf 135804653068439)) (lf 3178765)) (node (node (lf 990879889489084564) (lf 85769960849436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953567392) (lf 963882478497087564) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926708973774) (lf 1044953869933281288) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 864785693166534700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 134701181263908) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 7453376403172240179226) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 864791188308672523) (lf 1302663) (lf 1302663)) (node (lf 95119165653132) (lf 14227767348) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898653840) (lf 1103489671180615706) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007219) (lf 1044949476315889738) (lf 2007219) (lf 2007219))) (node (node (lf 7896026205551422750854) (lf 7895963154052764991516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362526773) (lf 1080963974181027894) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769429) (lf 1103512763743715396) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 10805829783) (lf 918826688061014056) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 963886876543598676) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 8781316788803793485836) (lf 123710025179345) (lf 123710025179345)) (lf 3490125))) (node (node (node (lf 11342585993) (lf 963856091224653852) (lf 11342585993) (lf 11342585993)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 1103496267042521096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 8191102056431446442020) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5436088337) (lf 1053947874981527616) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 123153356161076) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 1103486373316771876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147479)) (node (node (lf 118757994430600) (lf 1035913683047710748) (lf 118757994430600) (lf 118757994430600)) (node (lf 12013887643) (lf 116561118134336) (lf 12013887643) (lf 12013887643)) (node (lf 122610245001371) (lf 1103503968992739416) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 10805829789) (lf 819747499211669544) (lf 10805829789) (lf 10805829789)) (node (lf 954875284410613892) (lf 981902374564741206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 7231889365801174908940) (lf 15504007331) (lf 15504007331)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 8265006128515753967656) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603345245797105732) (lf 8191120057635816423436) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 352267) (lf 85771236081692) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 1053936878858616876) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 666609718516678668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 7453340379872779288612) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10805715081) (lf 12885426187) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8053882932) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 936838890701586468) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 10671595675) (lf 7822239228152575868956) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 8855401031261475225664) (lf 104465551409306) (lf 104465551409306)) (node (lf 990912328639266970) (lf 134706148212846) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1053934679835361320) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 14630715482) (lf 5973352517) (lf 5973352517)) (node (lf 135805324288167) (lf 7231844334202947633172) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293049477) (lf 1008900880973791243) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783047434250) (lf 954868679756480564) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040730831) (lf 1103500665357533196) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7453367404769078444074) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 1053959969609433174) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 8486367065097252634678) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103489672254357546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 33537319477261) (lf 954848889621086236) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819292335) (lf 8634112159970596012096) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034719) (lf 7674728314962298044424) (lf 53332690034719) (lf 53332690034719)) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 7527091331768779194412) (lf 95119098552453) (lf 95119098552453)) (node (lf 129206375243971) (lf 983140) (lf 129206375243971) (lf 129206375243971)) (node (lf 16108036326) (lf 8191093041535610290198) (lf 16108036326) (lf 16108036326))) (node (node (lf 647199) (lf 123154631229492) (lf 647199) (lf 647199)) (node (lf 33538124898317) (lf 1053954470104891444) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178595533) (lf 1103472078725873686) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 8191291225207982391364) (lf 974931) (lf 974931))) (node (node (lf 10256777044238822162438) (lf 15435874315) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1103492972131467326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 2214846491) (lf 1080949680529866780) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 123158993305676) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 6124985642184786214924) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408201))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495239061920104460) (lf 1103464381204840456) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 7453250305681208459296) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 1080981565829988404) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1103473178908606496) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 1044957173836922968) (lf 1859763) (lf 1859763))) (node (node (lf 14563942551) (lf 7084324429206577840156) (lf 14563942551) (lf 14563942551)) (node (lf 8120623145) (lf 918839883811356736) (lf 8120623145) (lf 8120623145)) (node (lf 15101272279) (lf 134705745281094) (lf 15101272279) (lf 15101272279)) (lf 3391773)) (node (node (lf 14966579355) (lf 92365688045608) (lf 14966579355) (lf 14966579355)) (node (lf 5704884293) (lf 123159530176596) (lf 5704884293) (lf 5704884293)) (node (lf 1013431976714764496) (lf 7453178237092054122508) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 864783495485456424) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023109831) (lf 1035945570093285462) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 7453340366678639755276) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 864783491727163403) (lf 1400971) (lf 1400971)) (node (lf 128104447402149) (lf 864791188308672564) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 693631316683603980) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 1044949473765752868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 15435874356) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 127554355683364) (lf 121510599237781) (lf 121510599237781)) (lf 1693419988264583256)) (node (node (lf 10671579283) (lf 7527136358968959959068) (lf 10671579283) (lf 10671579283)) (node (lf 4094074925) (lf 8634058116775067467840) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 7453115184498247565320) (lf 14832853197) (lf 14832853197)) (lf 3375405))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 864785690750517292) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658427460) (lf 126458870415456) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 127008828350631) (lf 7453232284685629177876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 94566053412871) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204227498147) (lf 105559827677236) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 1103469879568367636) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107241) (lf 1071984266072408106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801122309) (lf 119853479051275) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094074917) (lf 918834386253217846) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 1103500667370799146) (lf 122610110881943) (lf 122610110881943)) (lf 3482023)) (node (node (lf 10478020865789331144716) (lf 8265105201110486532124) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592305) (lf 128655746220096) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 7674737322161552801800) (lf 123710025195735) (lf 123710025195735)) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 819749698234925100) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 15436021862) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7231844337501482516506) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 9060679732) (lf 1187975) (lf 1187975)) (node (lf 11068316686594672508964) (lf 963886874261880884) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132505178579089) (lf 1103489670912180246) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 8781623064364780814404) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 15704342539) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 1053942375477182518) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1103490773510832196) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 2080595991) (lf 7822194198753371848744) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (lf 3244363))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 954857687056285740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301387) (lf 1103473177297993736) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 7969876233336327274528) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 963875882702389312) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 1035947767908483124) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1103490771094913056) (lf 14698602707) (lf 14698602707)) (lf 991349)) (node (node (lf 14563844233) (lf 8633850931400998748188) (lf 14563844233) (lf 14563844233)) (node (lf 8120705065) (lf 7896161332227578953792) (lf 8120705065) (lf 8120705065)) (node (lf 52232909840411) (lf 1103500669518282826) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 1318945) (lf 92367030222888) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 1035944470581657684) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013430876934635680) (lf 7453205258689818394636) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 7896161319033439420456) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035945575865442438) (lf 131955757547606) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400238163494748198) (lf 8781559983183671934988) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 80999653353768227677749252) (lf 11275427880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127554691580068) (lf 981884780365135924) (lf 127554691580068) (lf 127554691580068)) (node (lf 6375989323) (lf 1103473177566429196) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1044957170347261988) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 116554944118795) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 131949449314356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9002984002601856041108) (lf 1103489671985922086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 208915397509180)) (node (node (lf 1286173) (lf 864776897073512476) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 8634085138372831739968) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101304989) (lf 1044926382142177288) (lf 15101304989) (lf 15101304989)) (lf 3522861))) (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 981879282806980652) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 131956428636256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 8191237155624174780436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980775231620) (lf 105562176487476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15771984035) (lf 105561169854516) (lf 15771984035) (lf 15771984035)) (node (lf 6510223439) (lf 1103486372243030036) (lf 6510223439) (lf 6510223439)) (node (lf 1085498367919587536) (lf 936857579513495600) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312389) (lf 1053965467167572064) (lf 10537312389) (lf 10537312389)) (node (lf 93091568025196665124454420) (lf 954863183272247350) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 134703730999344) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 86322065875085) (lf 1008892086491807772) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575905) (lf 954875277900152908) (lf 4362575905) (lf 4362575905)) (node (lf 123710025162911) (lf 7969930263337716285448) (lf 123710025162911) (lf 123710025162911)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7896071249239915102252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 134699302215688) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13355992209000575352874) (lf 7305676349792728727578) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1302667) (lf 1105972) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1053958868151468084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080978823360118928) (lf 134705744887830) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023669) (lf 1044953874094030918) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 6346436651858344083484) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107986125593821334) (lf 1035927977907241014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 1103503967650562116) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 6375596055) (lf 94569274638376) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1080976068808933452) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 7969660049559096819724) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391821))) (node (node (node (lf 2751602697) (lf 864776899422322716) (lf 2751602697) (lf 2751602697)) (node (lf 1384489) (lf 981879284820557868) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1103489669972656136) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 1044957170078826528) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 105562176782400) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1035951066443415604) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1103512761327796256) (lf 14698569875) (lf 14698569875)) (lf 2007253)) (node (node (lf 118757994446996) (lf 918820090991247388) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819259563) (lf 8634031095177303195712) (lf 12819259563) (lf 12819259563)) (node (lf 12765696388194831515674) (lf 134705745363024) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293473)) (node (node (lf 10625756950164884652048) (lf 7896026211044618059816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 1080980466855444564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 7674584201973245181964) (lf 7181492323) (lf 7181492323)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 963862687287787560) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 1035947769116541018) (lf 4765294601) (lf 4765294601)) (node (lf 135805726957799) (lf 1044953870201716748) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112709673787525) (lf 864785695783780396) (lf 112709673787525) (lf 112709673787525)) (node (lf 127554691563656) (lf 1080963973643681844) (lf 127554691563656) (lf 127554691563656)) (node (lf 7449862223) (lf 1103490769752735756) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 1044939578295173158) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013756563) (lf 116557561659476) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 7822284278442500816950) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 1103500667102363686) (lf 52232775721031) (lf 52232775721031)) (lf 16376496348)) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 1035933474257403968) (lf 12953575599) (lf 12953575599)) (node (lf 8265136760400524181660) (lf 909801896485978120) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1053936877918650412) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455107) (lf 128650914381924) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 1044953870738587668) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 116557561364532) (lf 647185) (lf 647185)) (node (lf 33538393350187) (lf 981896874993221684) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 1103500665894404116) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990739664) (lf 7969885260326791331908) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 954848892909928580) (lf 9060679780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691307031) (lf 963870383869182006) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 16443572272) (lf 135804116066455) (lf 135804116066455)) (lf 3195149)) (node (node (lf 990879889489084556) (lf 10469802012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581246) (lf 117661435084876) (lf 1581246) (lf 1581246)) (node (lf 8265145767599913156766) (lf 5534689831825006821388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707747) (lf 8486367059599694495788) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388921925) (lf 134704134053968) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 8781559990880253329434) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 954863185621057590) (lf 1433735) (lf 1433735)) (node (lf 129753983303844) (lf 981902372551442484) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728595) (lf 1103490770692259866) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1071984268219891786) (lf 2023651) (lf 2023651))) (node (node (lf 10805764245) (lf 756690506016423964) (lf 10805764245) (lf 10805764245)) (node (lf 3691421737) (lf 12214796342) (lf 3691421737) (lf 3691421737)) (node (lf 8120901717) (lf 1103492972668338246) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 12819112095) (lf 954855485616848936) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 117661971955796) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 6125012663782550487052) (lf 123710025179297) (lf 123710025179297)) (lf 3539277))) (node (node (node (lf 756683911430455428) (lf 1008892087498440732) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670247) (lf 94566053871660) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1103500665089097736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 7453250307880231714852) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1053947873035026443) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 15033172020) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623764) (lf 1103489671851704356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 8121147447)) (node (node (lf 1269787) (lf 1053928081825628188) (lf 1269787) (lf 1269787)) (node (lf 12752142506) (lf 8265105220901695832128) (lf 12752142506) (lf 12752142506)) (node (lf 120410684874907) (lf 134705745428568) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 123705863954589) (lf 100066832859176) (lf 123705863954589) (lf 123705863954589)) (node (lf 116561924366468) (lf 119861129461846) (lf 116561924366468) (lf 116561924366468)) (node (lf 15772442819) (lf 7305676342096147333132) (lf 15772442819) (lf 15772442819)) (lf 3440987))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 864783494143279144) (lf 15100813469) (lf 15100813469)) (node (lf 118211393151171) (lf 117655798054998) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603345245797105700) (lf 1044928581433901068) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 128654404042796) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898083468) (lf 1103463281961631756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 7674728330355460833316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 12886040640) (lf 14026940553) (lf 14026940553)) (node (lf 1071961176664260774) (lf 819252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 1103500666968145956) (lf 121510330785989) (lf 121510330785989)) (lf 16577781943)) (node (node (lf 120407194837147) (lf 819740900799725596) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575925) (lf 963875881427320896) (lf 4362575925) (lf 4362575925)) (node (lf 999919527894007962) (lf 5460866824533992112136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 128654135607336) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 123153356193888) (lf 5436383241) (lf 5436383241)) (node (lf 128108608413863) (lf 7674566191972782178324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 94564711235595) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468587) (lf 963875879145439284) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 1103503963892465676) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 7674755355251759988778) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 29139004465157) (lf 1053959967663112203) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466531) (lf 8855301946572114755638) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 1103490771766001706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3318163)) (node (node (lf 33537050976269) (lf 8634031075386093895708) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292319) (lf 1035933475465379904) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 7969876220142187741192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (node (lf 94569275629730) (lf 7822239236948668891180) (lf 94569275629730) (lf 94569275629730)) (node (lf 129207314784459) (lf 1053968764695822438) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957033582760) (lf 1044926383081701398) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647215) (lf 9060515892) (lf 647215) (lf 647215)) (node (lf 33538393350181) (lf 1080976068271767604) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 1103473178237517846) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007715) (lf 1044949475913236548) (lf 1007715) (lf 1007715))) (node (node (lf 10256777044239291965446) (lf 1080992560946429963) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 8634085132875273601078) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1103496270666399806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 2214846487) (lf 10469965852) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 112158239916108) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 3490121))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 918828890037256236) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495237412451287052) (lf 1103466580228128776) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 891800691847594016) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 12214951990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 117655797940276) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 134700912214048) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1071984269159415896) (lf 1728691) (lf 1728691))) (node (node (lf 14563860617) (lf 7527046286976412385308) (lf 14563860617) (lf 14563860617)) (node (lf 4362510377) (lf 8486421113790339317824) (lf 4362510377) (lf 4362510377)) (node (lf 15101272277) (lf 127556637384774) (lf 15101272277) (lf 15101272277)) (lf 3440925)) (node (node (lf 12819095703) (lf 1035920280117477416) (lf 12819095703) (lf 12819095703)) (node (lf 6778626117) (lf 1035944469373681748) (lf 6778626117) (lf 6778626117)) (node (lf 1013431976714764448) (lf 8781343810401557757964) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 105564391079976) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 126458199326806) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029808136231) (lf 7453376395475658784780) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 92365687947275) (lf 1663115) (lf 1663115)) (node (lf 128104447402121) (lf 918834384642424884) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 1103469879031496716) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 8191327236412815376420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 981901273039798283) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1080992560946430004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 1103512761596231716) (lf 121510330671253) (lf 121510330671253)) (lf 1007723)) (node (node (lf 14698143899) (lf 7822284264148849655836) (lf 14698143899) (lf 14698143899)) (node (lf 4094074909) (lf 981890279936835648) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1044916486537379848) (lf 14832853149) (lf 14832853149)) (lf 3440941))) (node (node (node (lf 1597587) (lf 3506539) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 918828887084269612) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658411016) (lf 1053965466160939104) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 135805726941383) (lf 8781397857995132813332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15772000427) (lf 1035933474257109044) (lf 15772000427) (lf 15772000427)) (node (lf 16040714439) (lf 1103472078591655956) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 891817184522125360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182836931262867980292) (lf 1053962166686400523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074901) (lf 918834387595395126) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 134702925594672) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 10478020867438799912972) (lf 963856090218020892) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592289) (lf 1080969471739166784) (lf 4362592289) (lf 4362592289)) (node (lf 123710025195727) (lf 7969885227341442498568) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 94569275629700) (lf 100067101294636) (lf 94569275629700) (lf 94569275629700)) (node (lf 129207314768067) (lf 1080992561483350122) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 8053489675) (lf 1302673) (lf 1302673)) (node (lf 11068316686594672508940) (lf 1008922871206674484) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132506252353681) (lf 1103490770423824406) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 7969930297422576746566) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 1106040) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 1080963973644058678) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401685) (lf 1103492972534120516) (lf 5973401685) (lf 5973401685)) (lf 3277077)) (node (node (lf 4228112411) (lf 7895981175048344272936) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617)) (lf 3293515))) (node (node (node (lf 1368199) (lf 774704900767711243) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 116559775957036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1103475376321282056) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 8191237162221244547104) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 1008911876090232839) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 119854821228596) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1103496268653133856) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 14563942537) (lf 774704905868115996) (lf 14563942537) (lf 14563942537)) (node (lf 1405158271735988264) (lf 8265096213702441074752) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 12765696389844703002698) (lf 134705745313866) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178785)) (node (node (lf 53328528793629) (lf 11274715176) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289283) (lf 126458065109076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 6272631652368769122316) (lf 1859683) (lf 1859683)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 8265096200508301541416) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486466157489704943750) (lf 14362280022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 8191291194421656813580) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000833945388945089052676) (lf 94567060111404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044928033423917192) (lf 1008906378532012084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731147) (lf 134699570036748) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 909818389160394790) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403111059) (lf 1053958870097805396) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 16107044916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 1103490771497566246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007277)) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104207390) (lf 8855446067257749012544) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 14832804045) (lf 7453250292487068925960) (lf 14832804045) (lf 14832804045)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 1008900880973856812) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 15033368672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394310) (lf 1044943975133790228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 105557411659787) (lf 139275) (lf 139275)) (node (lf 8633859947400709554314) (lf 12885426228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1103489670777962516) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 999917870841004080) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14295474325) (lf 1053965465221333003) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 8634031089679745056822) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 134704133701680) (lf 135804653068487) (lf 135804653068487)) (lf 3260681)) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 8486457149184428113996) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 8191291192222633558024) (lf 122610245099727) (lf 122610245099727)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 8043645201829859950636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 134700107522068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355992207350703931434) (lf 7453250302382673575962) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1433739) (lf 425995) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 1080980466318344244) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966672) (lf 765696607303057434) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 1044957172628963398) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 756690502795198492) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 1053942376416755766) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901719) (lf 134705745264708) (lf 8120901719) (lf 8120901719)) (lf 3277079)) (node (node (lf 6375858207) (lf 819747494782468136) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 13691191372) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 8191020978444014092300) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440973))) (node (node (node (lf 9740061023700435124228) (lf 954848891969896476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 119858310889516) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1103490769484300296) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 7231871364596804927524) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957257) (lf 105559827677195) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1053965465221333044) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 1103473179177041956) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 118757323341960) (lf 954848888547082268) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819259547) (lf 8855392024062220468288) (lf 12819259547) (lf 12819259547)) (node (lf 121510733373595) (lf 127557308473424) (lf 121510733373595) (lf 121510733373595)) (lf 3195173)) (node (node (lf 10625756967207516225552) (lf 8264961092519480180776) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112163408068740) (lf 131955623329876) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772475619) (lf 7969732107153134878732) (lf 15772475619) (lf 15772475619)) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 1008898683561574440) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 1053962167626055770) (lf 5973352519) (lf 5973352519)) (node (lf 131407277777095) (lf 1044957168736649228) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 918828887084204043) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 100063611633716) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 1103492968776024076) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 7969876236634862157862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 7896071254737473241142) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 134705745018918) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 33537051025429) (lf 7822338307344378200092) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575583) (lf 1053947873035321408) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 936823494652854280) (lf 1826911) (lf 1826911)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 1080958476085526572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 15704342628) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 1044957169273520148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 117656804573236) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1008918473160097844) (lf 26941055131661) (lf 26941055131661)) (node (lf 7584096337) (lf 1103503964429336596) (lf 7584096337) (lf 7584096337)) (node (lf 974965) (lf 8191246189211708604484) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 9329115236) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 117659958689846) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 134706147213360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 990878240020267148) (lf 1035913684256079900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567392) (lf 119860458373196) (lf 12953567392) (lf 12953567392)) (node (lf 1008928926708973726) (lf 5682263784414951669772) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774371) (lf 8633941012189639344172) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921869) (lf 16443572347) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 1044949473094664218) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 100062269456395) (lf 1695879) (lf 1695879)) (node (lf 129753983303820) (lf 1008923970718318644) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839167571) (lf 909811795379175450) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1044953874765119568) (lf 2023635) (lf 2023635))) (node (node (lf 10134659209) (lf 756690507358601244) (lf 10134659209) (lf 10134659209)) (node (lf 8120623157) (lf 7822338327135587500096) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 1103496271203270726) (lf 8120967257) (lf 8120967257)) (lf 3244315)) (node (node (lf 14966595743) (lf 963862685005807656) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 981901275053113428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 6272586616372495335436) (lf 123710025113761) (lf 123710025113761)) (lf 3178833))) (node (node (node (lf 1138699) (lf 1053928081825431563) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 11543543852) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 1103503963624030216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929895) (lf 7969759141945038684196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 105562176946240) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 126450683117620) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 1103490771363348516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986798679)) (node (node (lf 50029859676187) (lf 85769960456220) (lf 50029859676187) (lf 50029859676187)) (node (lf 12752142490) (lf 963875880085143616) (lf 12752142490) (lf 12752142490)) (node (lf 999920078253867210) (lf 1103512765085892696) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 12953329823) (lf 7527136365566029725736) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1008923970986836054) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 7453250294686092181516) (lf 15772442787) (lf 15772442787)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p35927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c26c441780e2105a80cc27f20311eb67df87aca08f17042e18f9b89da16123d7c8070f5d1df617a8067039e0e543be8f9a909b07343c0c33d0f011df63be884d0f591f463d887d0812b020407782c900820252822c02f00360fe27dcc10f1f7101f6035807ca08704540194a57946a29d41b48a56a083076c073503f82960482124c221049140f60b18542a0770bfc35050398b8e07da7efc04b0e93190c03e40c98e9203227d0c4a101cd1d5625180e68e9f3f7c04c474790721d3a3a1c0630192018c3a1874710b6213439887551f4201da81bc0851fcd1eee3ae87baa043018c810500180de4002802d00503ed407e1e5901e9f273e4c064503585de3e6a819c5cd03ed40c63dd87cb90ba1f2a22ac08f08a93eee0648fbb028540be2b285ec88b3023c22c5029839e020c814502d89461712815c33f0f0140a60889027867e3f9a812c0370131408e2e385a8a04309fc18b8f551f351d363a680c8a03f193c21d501d85760c3a80dc7430191093e1278254a03303d43c0501780c609ec01d8076a02b1cd43cd501381e609fc17487809f4b0ec418b478180c63f3c403878104a6003c0028fa49f9f018c39c87591f9d3e4e7c982588f13201c3c450118496403e11182de8f871ec43e14fdf9fbe03223a2c745019140367f481f2a0171cd439f414182220502804c4e30b4215c2803c5a118510a8604282a0a00b3efc3b850038a96179a3a0c789100e1d02800c62708293ffe10281ba8fcb084c2f647298e521f927fec54902ca14fa7a9c67d0c811cbe39787ee8ff7218c3fd485390aa214a3a5c74b01911fa643187e88f0b1e147a9830e9ff709941a84ff989921ae27fbc205038106de08081b69feb058c14d4ff3894a039a7f8c4b10b813f6e07f8fda9fdf216c3c24fed8bb615127f5c84d0ef93fa63b88735909a1cd27d8c06704fe3ec27f3c06501923eec0a44fc78f2e0c5a3c3c7871f8e0c4a39ec85d0e793e5e7cb83129fcb3d04303486590ca1c527f1c85d0f0d3e4e7c9877c9fc308341e14fd380ce3f4a7efc74310b61cea7eec0ef05920c4a7edc089009602b2394c0c90e521d327ecc74701911ef642687bc9faf1e0440387c09fab0b541264fd3843e09527e8c3cb0a4610123cec03701d63e52391c0650f391c7e03280f5051203243a187470e3e1c8c39887551f9f01dc00181409f9b013c7914fcb812a0c3c7e4c73d1f8f21743cc4fc5811e3f0e24f80e69f833eec064479d8f3a03227dfc84d0ea93ef607c83b71f313eee3aa8f93909a1d1a3cec7491e960502393c7270f3906de04481b71f253ee6032833106de05043d3875190b61d427dbc065007603cc7cac07701923e54398476190721d827dac20507853e8613a826b066e05023bccfa10ef13ece0e681409f6300e403b4faf876e0c3a7d6c85b0ef11d7642e875c8f73216c3dc4fab81921d7442e87449f4f03e47d34fa980ce09f41db825303e61de442d876e9f4f07cc0648f950edd1d5e3ab88390efd3e960a080771f471d447d0c85b0e613cee0478f3a9f3f01940a0423f8662011411f4f9d8e4e1e02414c8631051093e3c080c90e4e1d2a123c247003a093a7cdc21f04a53e661878f9781921e5c7cac85b0e853e4e02980ac908701bc180822104d51cb639688429e37014478d4f91895a17127c7c21307853e362af84bf1ec53e2e115822d0dd13dae2cd8f6a8e5f1cbc42c4f898dea1c727c3c15306a93e1637c870c9f071c34376872b10a1217e42f87149f033df42e84f798dfe100c29248618e2a17547bc88609eff174c7bec80b0e571cac43087149ef703942e14f7990c6202a7bbc13703753dd637a84e50ac6166409b8512909321243694f73899a1ae23f5c8550fd53dc608483c28fcf1f9c3fcc86d0ff11fc643687f09edf0dfc1c08327056d1e7e42a879e9edb1ab438e420b8b36028410581bc9ed7082405081bc9ed31b5c7874f6785f60ada7b2c6710b1a111c23e4f638e1a174426dc85310aa2032268c4d101a6136a7b0c6f10a9e137c27d4f5f844a088c1c14f5d86fe0e0c046822305fa0ada7adc5390a6604822a3c3d50a8d3d6604784a707aa11627abc3131eab1de47a9c85b0f2d1eae42d87aa9ea3107c6d94f4f80e21044382840e9e9b1efc7a5c8390ead3d2620886198c32188c3744f47811a0e0a7a2c0d901be00ca7a1c6ef0c163d0638a881910aa219279fc225044e1ba279ec071094e103a79dc4a908b13ce625880e69e6f164c2414f358dba1b8c2a14f3383be16f2798c48b0981200e42d88029e5f164c2434f2d819a036c10b4f2b8cf21c72794c5df1e4f128c26c4f2581c2085a791c06b052201f22a3c08f094e11422a0c5470dbe1502790c5e10e3917662ec871c9e2b023c1e78f149e3f12842dfc071079a10422ddc5bf01c616ea78ec4a109b13c6e035810700f93c660ef85df1e2f128c2e04f1588d6127c2284f138942103a788c6790db23c3e2cd871c9e1b1c442198f0b8ade3c2638a87f910da217a783c851102f218c40b4f058db219e4781c5930e393c0637386df04ca0d5277fc711086615d277ec6331de93bee08f81929df313a427580329def0c343554ef584520bec1394ef38e221684271856e9dd7154c25c8eea9de3155c2af8b7c9ddf2e1c2a98b98859b0c34166470d8dda1c32776c4bb097e2f0a775c4030859) (ReplayFast.packedGroup 6 0x44ee08180b0a273015c89bc471079e0fd289ac7ef109544ce3ec8464a263162c2738512a25f1fa440b86050d9a13ea896c4e70a2d43ee040808521f5195642f88270ca944ae0a987090a9144a63848352a24f139428a51258fd613ea891c847105a195a890c4e50a25447e413878ca23b1c240a98352a2370abc1c151198b3e160288bc58d088e15fa88ac58f2219444e41387d2a223202c2e8510f8e12054c2b18542a21b062c2c0510b8fd613f2884c13b0a2d441e413885ea20b156c27e84fb02460f840e0848703da12cc2eb510389ce15fa880c6d50e39400e0f69002a1ff1b6438e50fd826e144a87dc30d059d43e63ee90f78f2a0b4287ac2af0ccd43ce157837c8fff1f643ff50ef810e020487750f1810e021487350ef897a1192876c08301020e2c875c1f1035543a625184cf01cd439e2f98656a1cb13842ba47698fb21da2871c0670f821ef47ce8fd900160952870c087092e204a86fc0890202039a86ec58d0b09436e02b80ae9e5f115422c83cf1e5d426e084909aa1b3077c0848754a1af0194291885d1e9a052286ac2eb07620e52869c5f70cc9434684f874aa19f16540e04e159c2a183c70750cd809602ba865c5b709da15fa864c679090915e62bc8efaa18f034c06887470bee1a72862c33b1f3d430e1d881c92019430627685890b5a15fa82ac15b0a5a05ea3c3c2bb043a1e1a317c5ff20a918a6314862f0dd142fe2cb8f88a17b166438e50bb87b20f5c37450b98b2611f285bc33f02821d5c12950b5867e043c81a87571f3d42ce1409034a163128420850af89ca1442856c8330ffa15ba80bc21b202e1de41294e5d895e104272dce5d0c1e396a855c06d03ce039a854d00b012d429e338866aa14b0cf47cf50a3867a40d2850c01900f9427e3d78398a13b0ce481a504180da410284dc5df042d42660ef8216a12f165c38e50958752424e1908382a1230e7c0734f3983d63ce2847c69f0d3a42362fb866aa1171a2c07350898226056a843c03900ed42163068410a107013c03e508189621d1a83ac4ad20e941fe1e6840ea0fb0d2c1a186e89e730c1479c5077895a41da83dc75704b141e6337866aa0ef14e420a5075879a41b2839c4ad081d41c619e8fb2a0df165c289506d8a72103a835c4a109a541a6359871ca0cf0f34295840ea0cb00c41fb50638a4605223a3c3050d3d00563a38014a0c33cfc126505f895e16fa82ec7b50e291e1e17387870545416e08082050159412e18283a8a0533d0430447f7860a039a369c7f70da5409607f807ca0430f341fb501f820611dc058501b879a0fe2809c67305bd1e1604282bb043a1e127efc33707510f461e983d10dd10b6616c871c9fa301dc7d18fb29f971cd403b4fb7806e40327c9c2e91f253d26077804105923d227d4cf9d0e7201da7d2c10909a50d5e3ed884a869f0d3c37083568e8701bc3a14f9381f23ea23c2c2e70f093d4600f904a9e9302047e5474f81021d3a127c067049d3d1e0338f929ddf01c47a4486d85d24082435c1c71f6d21a61758fa490cf021c80f45ab893a16aa431c2f52051217624a8fd090b7022c7a348559de23bba424c06b1fbd1d260358748908b071c809483d8102409241dc42b1ea101de03180768cab1c3c32a46578e1e195a329c70f0ca5194638786508ae71c442b9456f8e2215ba304c6ef0c110606041818084a7019c129409981020262151c0850545060e0418182886f021c21b440580d2101212bc06704ad096e033825a84ab019c12a425980ce09620a4c0650291050e0328142828b01940a2414780ca051a21ac087086910e60438438812f020404b4839897a118a19ac6f306691406378850089ff1bc427f44fd8de213f2152c085054910ee043843a8aeb1c442ba45718e2215c227dc6f109f50b361c482cc8c171bbc30546058dde1812303c6ef0c0d20ce42a88488feb21543fa481990aa20623eac8630fa91d9643187649027216c80d47c990b620ca3dbc85b0f911ed63db87b48f4b1edc3d247958f6e1e523b6c7b70ed9204640988109003204c40047f790261fda3f7c8130fdd1f6e40987da8f8f204c3e3476b90261daa416c8451059209642288248fb321143ec481b908a206a392c86d0e49209e4368826904321b441047b18f6220f2403c8071075201641c88048f5320e43d4477390721dca390c85d0e411dde42e87768e2b21ac38a484b90d21c52423c8670e291b4e42586d28e4b211c36940158e4a0052390c721002940360798063201941660e782f1072940d603390349f6704440328fb2a003128480050098e2240227b3c08d1ecd3c8e02e8f229e2701c47894f1d820e3c72794c1091e5111460478450816b022405a40b1811202c277ec06f1df909ae037826a88a7023c2294457811e115a139c06f04e509be037826e84db01bc136427180de09c215bc08d056d144e37a8512882301c4208415b80da056a057c089015d02b604480ac8167022405945198dea146228ac6f50a29144637a85108a2f1bd428b4efb81163bea0c9c08b0325104e0388412882b01c420a440f80e2103a79ec3d51e79415e0838fcc9deb01bc77a47858f0a0a8a806d00d00ed41562fe8032a0a719c438e4791908a1e427d8c0f51f61414633c82dca09f0bac07c83b1061d413633c847c8283073c033833f0281412e018824ca093)) (q (ReplayFast.packedGroup 6 0x1c1c209527f88424a9241dd27f1b7220ec6dd527fa52249fa96ec7090a720d525e5c3e717953e462998f90a5b7086c17a8252a19b03fc866496792ce25ac1f58968a5b3139c2c052d78dd20f4496ac5fb00654b4e1e68f12a5a3187c72e4f6784523d9a967c2f506723d1a966c1b11df54b2e079807692bb12a42bd85c092af19c42fe84450cc925564aa895712c208ec4b54957846e08e44bc495592aa257411e8956a593165494352c7807203d403b52c5a58a2dbc2a88b98a58b15342aa8b78a587079c1d44699844209ca34bc69701ca1a62960c2af05b94afe02b80aca57b007c2074921924224442aa890c9243156c2a88920a49f183c92752bb8b36070295cc5970a2d4ade36c86d50a914ad620c8db6a56706cc05752b189c213ea942c21b25094abe3bd82549efb3df42eb52ad8af6064a955c07100da1b6437a86d50a9215a2954c1c701f23eea7a6cf4d080937e604080871bf14a9e2918142a54b3b042138ed2a547074c31f52a18b1a120a390c085043e1c8294fc08105d203bc3a6529d867e2112394c2c90131130639484c0a537086c129472f8e5e1c3294cc0f504fe0ba44098fbb0e62000c03b52979d8210a476a5295883a108c76552939abe109c6a652918846108476f528f843e093a7e9c2ef1fa5405e13d9016a34b1c248d2528d85923e5a945cdb3083636aa944c01108094a1e33b871ca50b09dc92b5283804a005c940c6f507f149fe769842b1da91efe3df87bd1e963f640048142a4fb10bc3e38858a4f71f2c3bd463f85ea40aa31dc63f0dba18ea93cc597224149de6e081c71b7949d62238664a4e719e40558486a0630f2c8cb9031086949b606f802524d949c61e58434a32b07348ca526f847a182a936c6750cde114a935c06f00da0c841aa526982d60f0a933c5f10c09499626f84faa4c701c403684e50a89052612d87570291498690c91108da71bfc3698f78a4bf15dc228525d803a09aa92dc6610cc618da86ac1c921a949661d6827d062d495e174824ea4ab1b8c3738232a4a70c841bf52518436493e17b8254a49b007c012802b00623be428a524b9e8a1042924c6272335491e06980d10d413e2e7c5826a8f9f10dc34088070f9d49160568f0f0161490e2b68182a48307340888148a47f01940ea874aa47b04040d980aca47713bc1ee86e8a4730bbc12d52378b1a10fc8654215842a132c2f45235895619741ee8452a467211c4168650a4630da4572522f80de09b401480e6a45b214440b8604a457139438486e8a45313a41fb522787d248962f98604a447054c384921ea44316542f4521f89da15fc8a28548a43b0f9c302521b83ba45f290cc559242f0fa489744f78d9a13dc304520d8722483290ac4470909484e2f892118c0a118c907c7db10394836049920b908e1f6423452098e1214fa41cc3571071481e33c80ab05bd48162b39130a407015c05a508d811e0234846484190322102900c72b0d9213f28ffc5df09a547f60b483c29cef234409588849c87390c19e8e76a3f712ec35351f9897a3e028fbc1ed078547d689a9154a3bb164c8ee51f3811e022401580190ce2478a8f8c3eb0c0947be3f784faa3db166c24151eb8cd619b4337869ea3d30fdc28b51e78d121ada8f2c137037d477633a91dca3c70fe424247a190361e828e7c089011a473a8f0c5910ac244828efc7150eda06b28eec08f0112132424151db8be6181a8ecc4330add475e27084fca3ab023c045858b09ce16128e9c03700ed185e30b86e8a3a3211c39686a6a39f19dc16f51cd908e472e40d8604a39308e48ab51c7905a194a8e2d1070ca5470e8478668a383022404682dea37f136424151bd804e006437a813c9f37023c0458f9aa377156c8d751b9840a0efa8dbc0890116165410381bca36b1cbc27e51b38ab646c627091afa21621928d6d13509f546ae376870d10a246a640b872b0d8e181a8d3c2fb045209b250cc0570161284650c83e7142146960a984e50a22150c2a284ad0b7d468e11782310dd1468637482310705467e77985550b421fec40585d2a33b0214173874aa3370884146826c8877124c1e58405206210ea8ccc5dd0b85465e24b83cb0c1e10128cac1111f75464e22984590b1a453a764c087092a204a737c5c90b5139b673685c90b9e39ba736cec90b9a39b28c8c1dd01cd3a660ef80e69b4312bc20a4d959b2a36841408e989b2b09f41448d948a6f13bc29b83d90dd1463e276910ca31b17cc304518ba2fa039c0458382a313117c22e8dcca30f19b43388450a30b04240808dd29c5f0ba41768e2ea3071ec43c551818c6609ca8bfc64f0d0545f604682fd01cd45ee3388666a2f3043c0888dbe9f7701947dd517780ba00ca10ec21d05860a828bac5f90e0e1ba28b9c0d301a21a728b8c67922df028c16f42a385ce087415d82a2a2db0394069916b84da45a600e807ca2cf1a9418b51658a62458e0f0811702b54586295915f895a10528a2c4a722893f060e38fc1028d457614f837ca2b70e6c190837ca2b3166c05581c0a2af17c4303515589be153427e4821904220528a9c59921f945462c88510a29f13b42c0514d85fa0ea28a5c5af08a545262738510a28f19bc38e514587aa10428a1c8191055444e02d83f687fb444c23343f387e6007c1fe514188de134289fc30d097e44f6423872d0d55) (q (ReplayFast.packedGroup 6 0x34406982b70062114a32dc1b711ae227c0438081010a1e4c32d857310634c1449c465b91ae06dc3c986f30102021438788fd1062222411a871521ee196a444c085010e39f40408dff0de6227c437845b111e02d40298888911f021c04280831cae02046ff81b511130cc4718483191fa235c0db88890de61e4c4378f671062034415b801d0062088c356c0d30106021c040888f1bf237946f98e0906f209dc43f891f020a0a5c32186ad128a104470a488f81a6227c22d8083010e03fc05a888b1ca2393c48c891f052e190c35689450822396a445c1b506f2222a418c8d70de6227c0db879310de3d9c47e888908b6021c040888f121e091c4188e12921f02040438df3010637940f28df900fe382413b891f10620a5c03588f70d76128c8be91ff10fd23de258889b85fe039a43fc087010238347048ded07820ec447b889a9063021c0428643128a17d432b887f1061223e7b3889f08b6020c04380b301620074025805500a60adc17e888b1ca2393c48c8927123d222e0ca8087010202140d9890f1232249c447888b123e447a493c70f0de6021c0428297120b190c4828944923f223c11e888a923324646c8827f1d01246613b827b1b39243e73c8e9b1c5a3a5c7318d93050a4b9247ec8d7036e1bcc44f879310de116c0418081010a12a422984550062007c1e783dd07aa15ec47e8ddf1ca6395489d84191cb124162fa912291fb020c0408f67056e034417e82ff01620dfc6f38de31bba1b84454c60f0c822512444c6f3113e1e4c437845b0cf521e6256906690df1c3c33b893b220e43c23c9c38d0ae6196e44f808701021e3432d88a68f1b227c04380810cee1da649d865ba1e24c0c4174573928e19dc45441b791ae06dc3c64357897a17420dbc76911ae227c0438081010a19cc32d83570e2215cc451892d036e08f41f582d10f26119a2b9c8d70ed2196c1ab88790ce615cc44f845b010e0204042857b031634a465080b302021f761bc83c0836f196c3398081010a228c496890f047a43e40db47938f2a1f7232dc673071a22ba2bcc3eb11410d5e46b86f306ae235c44f8081010e4bfa0dbc0870102227c23284b308ce0f8497d90ef126e19cc38d8083010a159c2f6851922a2077c0db84e7259a379432d8dde8ae74bec44f86f3010e02044378573108e1f6497f4573a5f6227c43785730f1a19cc38d8083010e020443c81e50af243b423383e1262a1e4c3b58889128606b41f581230a2e247a3c6d2fb129915ce97d886f0b3e227c3798083010e02043c68673261223f4423885f0fb21fe487784670ae624dc1f083eb125e249c979891891fb19cc0418081010a1c44497818b19ae0b5c646478da5f6253448292fb10de167c44f86f30106021c040878d21f64c3447e884710be1f643fc90ef08ce15cc49b83e107d6228c450856725e523f638888790316228a3c6d2fb10de167c3798083010e1e343ca87f90e2a15cc43c818b126121e60418087010a337c32d8cd690df0e1c98f867311f91da646b88792266227c043808125fe1da433992fb10de43b63ee887f8f2a4c523b4d2fb10de227c43f88fd262624dc877876921d94c4e44f871b0106021c04089270bca179c25981ed08ca1da40d54927a5f6227c2b38927123144ce97d871b2632227c379808701024c4c339931d263e211c98d9132a63f0e1c1c6889aa63b1c44498531b8976227a989d2fb262624dc44f86f30e36020c0438081125e23f43888387108e212c3ec880108ca43942598919262f159c2f25313a5f6227c87787dd0fb21e549898673262d4c4e379892f11fa1c441c3884691ef08f447b487991ae4bec43c9313126d4c660c585810b061b9c1c1865b12994c4e97d889f21de1f743ca9313262f22bc1c6931581020214457892312854c4e339894c90df0e3c1c6887f0ce621ba988c6f3010e02040598ca1108e4c3e1c7838d10dd21e646b871b10f24c2e10985e6924708f41684879a5f6227c2b388792616248a493c087010212ec1f284650fae1fac7b08565124d248e043808109760f9423287d70fd63d842b28922a61b4c24453530b8a96227c379808701020fac23387d70fb220643f5850109f61b2427b8333108d21e644f871b0106021c0408085123219cc4508915071a08f416887930ed61f6c23284b30bd207b410681ab10f14c263398938926f227c0438081010a24dc33988a512664c1e1c69305847a0b443c993038fb64c061f38466a5f74bec44f8087010220bc3ed92ff8976119297ec18b25b14bee8788942a5f31bcc88352f7a266211a44fc89f12854bd6878823d071a43dc418511f85a2447c878490986420d4244fd2f5121219cc338889e92134bd437989090cf24bdc45449098de6242497bc70f21e217cc415882d1032211c1968606a5eb1bcc0408085047a0e34168878f0f2a206430386c70e294bce2739150a5e300b400d824aa5df088413752ed867a4b8a975c6e50c79461e8c38666a5d30cf4140810f00724ba47cf80c301723ea67d48258a5d300e414087591e963e7439b8259017601da973c6e706a94b9601c90c2a11342240bd504f8576413a971c21b04f2094a970c4b125bf07ac2e05239843e48e249fc0590279242e1f5918c91a30e3c1c88a40910b234449f8885121604ac1f58cb6a54b164428946ff8dfe1bec62652918e12) (ReplayFast.packedGroup 6 0x250e38e8ca11285362e378838f0256477a4a1c08f1285362617f869c99430de41de49438556063c01982172556250c6508d709287152c4a185c90b9e39b427c8e289287250c76285cb1cd534a637e8aa099bf156c2a68ae699af0d8c5504ca199e217346bd4c8d877a085a4aec70f0ca9253667585cd1aa9251e3878b12928713e471c85cb1c4d1f3e24b87ce927707a482a484d8502213249cc2eb24b11e061408780926f0f9c909493381fa459a498c48f1cdd24be2b191a4925b03e47d7492783aa435a48fc1d32169246617a90b6920b0ba480c486d81ea21b2457c4b324fd22ae33992c08e53010439448a980ce4a7a390c0670e41229e94a9296914b074492148a38b1a4852450c6f52455227e0ef9198911f074c862488b85e20a82434c0f910d1219e24988668b57075c2d5485d80d22172440c58f110122262c592fc90ff07944ae486f83ca4ab2424c59b24e520f62c991f290630c0c8c0478d83d6412a3b4c58f231d1ab60ef909a8cb703fc424457981d620f22b9c04b204906de02e83f6816719dc3378675013606dc06980b30162245400f8456836f19dc3378675013611542298915003e02d204dc88907fa02c2026c04d0cde06dc49d88d7113e020404380850ce64c1c455407f80aa0932026c1b711ae15cc0268081010e1da444f404d81360204043804d010a37fc46b867700fe039415b82230cb501fe04d804d0f1a020404388d7036e15cc38d87170af21ab403f90691c251ab60408085010e37fc33b8f670106379406882b7003a088c1bc8df310fe082498f86ac8f1b19dc040808711ae00c400f824d0cb737cc4a1823d115d15e604d804d0102021c33b865b11ae227c22d878d0af212cc23287d926211e36040809b010a021c0268dff0cee3d9c0418de511ae06dc32d85730e36034406782b7003a00b41118379032637cc2bf878d09ce04f443f8dd1020a0ccc4934579810e02047088677010637940428dff0e3615e4707807f006200bc1eb82b70afe03840c9407f8102021c70885791c1e19dc0428dff11ae01fc6f9824704461e4c15b82ff0d7501fe03886770f1a01fc35d87938c8610422bcc081010a021c6ff86771ece235c2bc8df30446093402784211b1915e61ff8df90cee021c040878d08423634035807f1c2a2514321863a80ff19dc0418081010e37940428dff00fe0bfc1bc80e703b221fa026c8d7036e227c22d8831009a19ea0fac45508a6139c1e78516809b235c0db88310136227c22d871b0e2e0204042804d01a622243c9404d91ae06dc32d88310136227c22d871b0102021402681f510de127c25584a71c0237f44458def0af210846c5488b8102021470080831bbe38141988dc7036237a42f485cd114a08f4499486f81360214040871b11ae227c22d865b036e20c402681f50e2e1e4e22983cf07aa37ec6fe879320d2381a3c9c081010a106470041f5810602047b380b701ca12ac25382b7006208c422b818b0b0237746f38de30dbe22a205bc45508a60f6c886404d91ae06dc418930f11ae06dc2b9870f113e1bcc0438081016e013425992f6809b235c04d8081010a227c22d8e0103ea007c22984a71bfa10846c5804f009a37bc1988dc683eb026c04080851c02235c0db88310106377c44f845b0e3607d407184ab094e37f42108d8b0af237bc1988dc7022a05b40c9813d0afa1124357c3f70a2115e612382910d7507d604080851c02114c1e783d51bf610646fe40b791ae06dc4188573113e116c38d8717010e02040428f6707fa02dc25986af20d2127c23284530fa60f540fa43fd803a007c14bc2b701ca114a05bc8d7036e20c42b9829707fa0bfc05b43fd913e116c15b803108a612ac05bc70f010e021435d8749128a4be405b4297852e235c0db8831013615cc44f845b01020adc12680e505fe114c35d83d50af20ff43c6c88f123d15e638786f3010e0214482429791ae06dc4188f670136227c22d80810062088c22984a7052e0ff66fa8df10842362214bc8d7111e0a4c48f41f58c76209c4a280b78bea195a04dc8d7036e196c2b9889f08b621bc3c6867b016e040c38d81010bd203fc06885730f1a227c22d8087010202140fa809b052e3aa47538e650b9a229497a8932852f03442b98f67056e00c411187930d5907d60438085240602d400e82b71d4a365c2138ea6816f15cc3c6889f08b619ec44f845b0162014c0598a190e361c5c0418087016e0e34453888121e2228c41788010aea439426e8517114102de22d80b100aa012c05981950e1e1bcc05b8001017e020c0438081010a0a5c7548e571cfa365c0d9888f1cca01dc39b877303ea173497b429788b602c40298055009600740598f67056e0bf417f8579111e247c1fe9069052d0ff622d80b30162012c02a80530af2286435d83fd0a2e1b9c445837e8af3065404180871c9e3a046c88e2b1cf23a140d9827f25ca39821fec08701020214447891f0c8625142fa857907fa195a440c18b0b0521be46b81b70cb615cc44f845b1232034c22a8453003e21bc44488d7113e116c48a80b490df1bcc33b809f11020e3c4374919913e116c41880b30162007400f845708a6039415b89158e36243e0c588fd8b021b9c1c145798af20f9448a4579847a15e2447c23b046e229a418c78d0ae7227c0438081010a15cc1c688309113)))) (q (q (ReplayFast.packedGroup 6 0x252c736912318a2252c15380ab0b3643e47ac808f0862289c8cc8b95040e06f48789220944f31448918b8d12970a9c5f980ab1842289c4a550f9804a43e24a5c94b1f8630c2513c4e10ab643dc7c28c490e1a1bdc37e836b16b2289c190839b1ff546662cd9198a34b0e1c42f519989c21c443798bad070e219442f87eb0ff24394779817d182606fc0de812309fa152c0ae8540a31f140427d833109ed37765f58ddd16f5365e8868d97070e195c2f98ba29b2f1bcc6cb518186d22e8a883c6f3188a37745d94e57a20e395c728802508b1459e1c38b90a26705f487250f1893e132c878512586c62aba891c2a7053e10c45898af12246443456d51238cae17cc583510d89c202ac2cd808f086220ac41787eb100243940be81bf024613fc1f08849093e1164012910c9f87166c047820d042a06f491081851f85447e55283631521381e7038aaa952b0d8c54a510d837a0424885c1fb01cd441e055859b011e12ac22c8025079e212426680e70e3a061436d81bd03ba0dfa87dc203037943e606f8458a1ef166c42888590fd220448824e558de2395272bc0ab0b36023c35c8e5108d6133472b90f1830a039a877c7050a7d43b66c88c1a96830d7c5a050d789fe43163f7881c92f725ec1c58aae971b0da45c650b786d22eb285ac1e12137045c0c9508986d22dca834c6d109f93ebe1ad8b5a9c13042426c4e0786c62a5a6fac8110bad067e0218f590862067a6cbc3691b2d37c61c78387133524964bf838b1569067e14f819f0b263c1438e86eb0db61b546f889251c0e1b543758e091bea39944de4df58e1e0e3c0958df51c2b37a470a88649c131bac704838f138d38161cd92529beb152c2a8853f1c0924965f98c5113863c142c9838f0256308438884e110ca217c3f587f909fa43942a5855102fa17942f3853f124a0dfc26584c3243537c67d78b12833f067c3798df51c0e1bcc8348df1071e26da834c6f320d2271c2ad89b309c226f42f98d910cae20ac3f5832f09f941a638786f3071e04ac7048de910ca156c70ac6cd221537d65f98c3113861bcc1c7812b18a2156c61087112361067e6fa8b131c2a2b6c57e8b190ab62c1c4c085f30cae20ac41788530fd620043868af10d8a43940cf84fca0cf1bcc6c88d8d132941762f891cca0ab44d427f504b9052409641f86a6a03317d46f44e0793560e3c7034fc18ab213f27d7cb071cca2b6a788c23505c53aa61d383529d371bc474d4ea78de23852752c1ff077d3a063798e8113393a6e58380611b213a5e27886e89c5b17cc71686049d0b0fa489788509d030e3c6cb4e7d80ba0fe273cc1f11efd39be1b38369144939b61b48b749cd72dd46c88b709ccb17cc32b8e639056398640c922690131fe44044e5b930e250a72cc4c91e5d395670a8b129ca70a9c0478e5108b2009401783db07ba0f3c7298e551cae1c6423686b90d7a0ef41ba86e90c3a40ea72bc71d090e1b6c266909106fd3956728808f014611cc073871d073e1b6c1bf4e5386f2064c0ec83c09ca31314715c4ab0d71010e71580429c9f42240bc4e3986b6238a718c38720ba0ee2716d1430cad38ae2c6818b1e221602714c67f17dd389e38686fb15d138566c88b069c270fa47b04e0f8ab22b7a021c0431c1d384620786409c1f1634706d0ff0b0138266c88c449c0f36445f54e059b223022700c12b235d2d465d0835b16a137fe1ad8b56928325045d14dfd86d22e0a6fdc36918a137e61aa83a89be701ac0b8406193020e2c55b404380c2010a4a0c3691889221e1b4894890e327140958bf480c337cc21f8443053e023c218888710e20aac0c8858d00c121c64388940910f16346f9843f053e023c2188215117625041c7888692831bcc4a0894a9beb1bb43788ad89be7163421f8443011e064415588d500c322ec01984cb014601826f8cd911851264e6f8838f070e264a617cc2f172b0da45ca4df19be2309c1b48b929be31bcc6c84def985e2d1e1af8b469bdb01947e04de98e1e448a6f3c1f11ef937961b48be89bc71b043954ddfa286181a6eec3871b21282e1b58a0a9b3b0e3c1c3899c9b2f36445d14999871e0e1c4cc49419b2225026c9c3e923192cde428870c91c325241af88e0930f261c1c78387131d261e4bb838b1549250e5688ad511f71bbc6c848b592fa0e2c558487583e206a2438c875116a0e2c43848cb918e36444654875871e0e1c43a48f591ea364447d493586be2fa248bc35f130d244e1af8b2292230bfc35b48dd86be2cda461c115027921de5598a9d06c62c52021c8770b1a10fc221808f08b60ae40c8837b06f20aac38e8043117600cc074803500c2042408384cd05c63624122864b19e6352c6c08ca91a7a32046c281cb05d6018c439c49d0e9d0186243805d05c5010e36a845b002e01b4037813d06b2237423588d5118601c4037806b00c22444021812b11060d7c4394043997e32d465b8cb11972318c0eb804305ea1264075874e922301bc0368c99190e322c64a812b067e21ca46ed283090d230e48d835f11b921f6892882a90ef163421f8443012211c423780a9014621dc047817d10fa22ee153818f01cd21f649a88c310fa24443878d8a90ef250c14f808f086206441558033122e21dc45d838f0de636444894943832204f44a14d918e1e17cc8914d8d86d226ea650c3691279) (ReplayFast.packedGroup 6 0x1bc45cf8389147228bc4b08c0187d6439c2c7818b037e20ac2c081230fd6137427f4b9f92ba37a46c8867d0bde25e46f2858f0316264e32086df0b01069e443829f0862069c4c98b6917562ad45d08a6315e717cc1f590e7047a450c3044993910e069c14f843115e631440ca829f086230045cf858913252e7e095838b053e10c43788d91184e2e7c8018e14980310c414f838b0de2364409581f1173f1c3c53e8bc70e2a024c3b681ae95e7065490a41a7910e0a7c579843124b2069c3788b9f175a04ac1c781950de210c43878d911326296c5b285890126385494f8b92973f28b45588aad07223642579c88706d22bca5c9c54b0de210c42c0914f07b63004821845295e70e2c2189259053e069c3788f67128e2c046c88af30b122e4a580c6f116012e4e6c8895d1bd2379433e85ef220219020d3c1950b8e39540d3838f02562e4c9218b9e852f00b40178296960328f45808ac507d6024c42587db08cd39561c583691ca94ab602a80aea33f0da455c511f963a2b648cf8b78963b2c7488f52ab8be648723d0c7a1066947ce40e881f0f4a1fbc368c6d1066944361ad8b48940b0dac5024887a3e6484c443910ca3330da48cc510d926a0b7416f845300aa00c405780d102061ae435e910d0d411b4636884fea53f05f46c5529798a24a565d6927f86d22c4a929c3691339490e2ad870f0de2212c48987ef09fa455426e912b16fd48263f785009cd71bec5c44e2ba41e119a700c35b165d2d9e1b289d894170da450549ff86ce284a4edc36916cd267e1b589fe93070db44ed4935893e38aa46ec4f503221602443d1f3130624d44438e6b133e2fc48fa88dc933f1bcc14f9213086236442f990e7071e20ac4cf8c3d903248724c1c93523e6484c4438e6b08620a7c4c191f518a22d361af8b5893071bcc6c890e7071e20ac41788190fb638044d091f506be260a49ac8871cd624d48fa8b4d06be30f249ac8871cd648248fa893516694826735829f23e6484c5e4920924670e3c4de52098e1e1bcc218884b12ba1f6c33e86b909660f9423151f587360ef2735cb0715b647cc7358b12a0cf127c2294e6b853e10c4873882b105e20643ed8acb1c030fac7004e5b8f461e943f787150d9213fa6f2cb0120322bfa443c29f242610c472d86f31bca396c14f91f3242610c444388b5070e0e3c4ca898d21ce0fac415882f10321f6c700c90b08ce08d404882e2910f396c14f84311726221c2768e5b054e0a7c8f99259242610c4700854b0a7e150490486e10daa4b0c1bf85770e392f065e3855b178138563878e149c0347d4379870f1bd2212c36687ef09fa04ac8334dfb86d22d92443ce5b0de60a7c9098431110e37964c38e6b1bca23ec5f948879cb6484c6ce88869b1b1b1c30248879cb60a7c2188887172723ec5d688fb1bf522ee89a8500910f396c14f9213011e10c45c98589248636342a585e70bca042424f8887117536368fa870f0de636345bf899509be38026c6d23302563632919c70f0de60da460384df235d2e4e5c991f5973e0da461e4b938de60a7c3879067025648cc5bf91f5172548ce14f83692465490e9219252a4e725d44bc8e2d87d638b20d3c6f115462ab4555897315620fac873855b1b2220ac41787eb0fb614040d384669cb7484c218829f1cb53a6e19091749cb7396c74d8b1290fb2a8c5568aa715620fac87384df258a21f292cc3d5094e114a929c5810dce0dfa921c3791c1930062ad8551180236445ff5233a20e3142915c70f0e554856582892511f62c42909c58f23ff062c70651f38b1a010c4878016a33f0d6c59c519986ce287a8b7c35b16850d864f68361153d459e0c99094a22337cc56d4f2d86420e9c1be40178086005c06e4df396f611ce1b48bf881bb0b7416f8e5108e60b6422c86db005e0e0c1be81e30325005e0478043087e163447e818f222203748b3801711863cb40368df2a2cf023c021843f0b1a23f40c781910886459a882c70f0be63f9206ec4c90e3a1b6c36a837d220a01b403780dd1bf144168b79104a2cf44148b382dd05be0894237837d22df0c1435c51678066448e05482dea223163421f808f0e3a45c436c86db05ba0b7c2c0837d08de02a40c7839d0d721af407386a100464436321824aa2131c3c2f99232a20b45bc07350f182ce0a4a876c7050c81410e24f85e4967f1bec37e8b3ea07f116424f84869f8704cc81f4e6f9cde2eaa26dc4db0e19266604785110a260f3c82148b5933222d2788cc09233e306a6eed1432319365e2cb83f1221132861af8b4e971b20ac47ac8192449232e37686ef1609221e5c688cb11ea221c6c88ca0971b1bb437988cc944f1fec8884a0f86da27724a5c36906d6283a3f3cf851619067e00f824a8087067c021829f0862448c4a587e7144e1bcc6ee4b1d86d20d7c58e4a278fce289c4a59123054e0a7c5c64b9586d22e425c6c4311b2e2e32489c36912252c861af8b208fcf289c4a582a7053e10c43f380ab053e2fac2f990e71056206478886068fcf02ac87c8fc308622e5488690e71852156c10287e6972b02ac2cd8c1b183217cc2ad8657105620bc42987eb10221c343629104944f289c5fc4b8d8de6459c8764a2792960a9c14f8a268fcf1384055859b22b206f4091817d09fa1f9c8724a278862309488686570be631124a5d12318a2)) (q (ReplayFast.packedGroup 6 0x6bc2c088fd038a03ec1ed829f1ece0ff42299019059e0b4409e8489250a37124b3c82f112e03b433a8966934f04ac8f9918c92cf0e344b3498fa41220724c2c23b13a9225e07686770cea026c4178677112e26144b8838f034d261633a867714d1225e33b8a7e905f03b433b86750136261444b42cb87d620ac41788190fb6242c1658466930b10c4583898f13021c3c4c2498f8cea2b2a4c2c39112c515f6383808f1c0a456c2be83fd23463a6c0194915874e45f244bc0ed0cee290a04dc71b01362452443c70f1596258c583447390ae209430840ed81da225c4438adb08e616348ff89a9131e0d7c8fa898488e7225c2398ada910f221c44b8adb134e2fca525c32112bb1c1c1aa490f8de246b244bc90f112e03b42c6888712ba47fc4e0495d8b1a47fc2c6895d12fe25bc1c6896a92bb47fc4dd4917908e206c6c9490f912e03b4487858d23fe270a489c35f1315243e525890f112e03b42c6888723fe163448b8a45071a259438e86d512262572522c70f14b5245e8ff89950e3a291448b4a4b86d2243e44b80ed0b1a243c8ff897c921f225c5258431121e489a525d21312f1244e8ad839b14d5243e40a882721ce0a7c487898091c3462c05090fa912f03b421f8887112e244c628858d14960da45d6871d0db21b6c2c0818f11c20f0c1de820f073a462a525c58d06d2292c5d64bc1a0d20cd25dac70902a6150a489c88701da225c4898b9c973f13242f44b9d988a1c3c1c78a5a92271c3c44380ed112e0e3c3788b9d14a21c3c095838f0de21634489871d0db216040be87150eda47dc0d44b9d910e03b444b870f071e1bc4528888701da225c2c68a4b2301225e5898947160e17cc2c6843f0862296c1c882970e3a1b6436d8581031e225c7318650912f023c44b84310cfa1ae426680e71cca0e748ae4b2d89921792579c6e7070929168ad839b148929ae7b3890894b71bc4528ce6110c9292e8ad839b0e3a29167b386d5121126e6233920f0c11269604989a48aef206c91240ed81da243c2bb89ab0aee26e45f94a2f86be2cea4dcc577110e26e2508c055016926e656d89a78de60e3c537896917d515de076890f0aee270c44380ed121e15dc4d38971071a1c3c21889a312c626f24d3c9610862251c4be82c592ea25e44b1897512f20fac2f992730c0a0b14715496387d61bc442588651b221f6c40c84670586242a487c58f121d15de443857712c604ac1c78431150e2f4c0498c3f134b1bc411e83eb1cb6119c19a87d90d96211a4b1c6f10862251c5628a3d0722024c42587db07ca119a4a1c36914c915de4a180ed110e0e3c2bb896312ce069c62249678de225a45e44963871e29a40d38a7e8aef0e3c1af89670aee0e0c190896312d62d4a4b1c6f112c5259e387838f06be259c4b589a522b62cb447e8093253d26961c7812b0de21c3c38a884b0fde25ac3ed876d086237ec0498d8b08ca06bc0be84b303da16048a785e909ba13f42a8855b17fd25ae3788969847a44124b3c6f1071e0d7c4b3915b12c7292c4b18a4492cf0e3c378896706d2258c52d496786d229424b1c3eb11e9250e443887c91eb17cc38791cc90fb2c1c56581a70cab0e44521429787220e2c51641a787d617cc38786f1239902de40c860481370a5c1fe809b1ece023c05b818b037a039407184491e8a16040df8f6f045e1b7c0ae82051bf103b6443809b01da069c32a887d134e163c0c581bd17e20814736487d853e10c49098969134a0e3447d4655853e10c455c8ad515a217cc8738c3d1055069e0768887034e2fcc3798f67053e49642188654834f10c4443829f01da069a32ac70f071e23ec5da8a6b0126406432a871510962f9c33e87950fb618ec16884670c8608dc50841a794620e444a140ed910e3d9c14f9259086203b490981a71386484c43e89a113762bcc4b7487d8de225d44b0897907d6439c415882f10321f6c485846705962e7a0d3c1a7242603b44438f6724b2270c14f843110fa23d42bb858f1c0a245c47d838d12bb0d7c4b148f58de21c7436c86d50dae16040c5895d11f6439c1c6882b12ce23d24aec96b071a40644ae8f53137121f614f887d0b1e49ca43ec71d0db216040c5927281db069c443829707fa026c14f8195027a03b443e8c51053e10c45174b938956039a517c70f02560e3c3788d91109637a43f786cd09fe13f4517858907ca2f02517c71d14fa2f1c0498c8690fb10c44a389930de210c44688d91160903b614f843110fa28bc09586f101363d9c92c80ed0aee0d7c7028b5896031c1c48440ed871e0eac38e86d918ae32e46588cbf190e160438a8069093202040be83790eda06a465a835f039603b417a90d0945f04ac1c7829f0e1e1bc44258de90fde1b342ae84fc90fb251c43e8993947a0e44580487d90fa0e44753487d947238b451741a78de2221c04d8f67053e496421881a710fa264c5d58b9d1569264e3788b93070e31446c88de912ba26ec2f785f50cfa163c0c5899318712e4e6f28b1090fb069c443809b1ece0a7c92c8431172621f45d686f1173b2e741c68a5114b630044b24b9d9b2237a44ae89950bde17d433e858f0316264c5ce487d92e6163c0c58769037a081c43e4b93834e221c04d8f67053e0da437892590862251c6f28a3d12fa0e242c7818b037e212c2c08b9302461fbc26e84fc9bcb) (q (ReplayFast.packedGroup 6 0x231e376870f10961dac432881910a6139c2c5858102fa237437a808f10ea048c28985170a960f841f88363244a231c54c8f85064225cc57f41f5852e1bb40be870f0d4610c401288651096214c40c876b0fb62afc4cc90eb10ea291c091910911f6144c28b81f505e6152c1f084891f0a46343429183043926665518b35145900965ce84530062009400f856713312e7624f9316957f28dc55f8b3581262cb623381ad16030f840918516948f2b040498a38945f19dc00b89a98b163e224d2c70f0de60e1c425876b10ea048c289854b1bce12e45eb49738e0e4b5a4b2c54b0a2525862c584e7009b017402c8516802f005c0268bf281bb1bcc5f5896914dd01364b28017134a25845fc804d0cea037400b89a909561164018802f12e603841ce82ff06fa0e0436d8f0f032525ce15b915b12e526a6026867501ba43e40478977093e133423684590e3a00c436d89a9073a0ef24d4c0e7056e0e7c1be49778cea1ae24b9c35f12e5037633a89771ca603724bbc67512ed26964b28017009a115422b80e5093e12ac018896b056e2fe48ad8a2f15b525ce3798b3512d2291a4b5c6770d71259600b8df312c1258e190838492c3005c56d48fd89be22d61f48576910f47bc40e43fd89be2fea165c23d0476272a14bc29712c20e244b941af870e0e3c1c6896481670e344254017809a005c33b867508aa115c0728031056e127c38d80b30bd2038c109802f040e026a059c04d002e19d433b81af009a005c33b86750d4602ca0c0c6370c82190c13540b388620b2c22a80e501c6115c0178031056e0ff44d2915b110e22d447e818115160e3405948fd8e1e29ec4b18bc4830306041c685a2916b1c3c53b8963177d221e622887d86be2d4a165cb1915962c1c57e8a4315e20fac2ad888709c213ec16587ed21ce206c160890a87fb065404d887d071e25ac059401787fa005c45a804d041a0b144e148b5802e013447e8c21187e2c4c5438c5118621c44270838d0ab60fa448741af984230fc5898a8718a230c45e9871109c20e342ad81a787d6243a076c55907d213ea00bc04d035e08341fe8017034e03b2106c49f1169069e0d385930bd21bc41068207042b25bc4b489ba841b1bc41b48207042a25944b48994834f10c43788ad1244208344d481a7070e02ca568c9bd12d225c20d3c1a7070e26a2076c1af07fa03b42c984c90bd2081c4c040ed802e06bc1fe804d0862115424f80ed058b081c91040ed8e1e0b144b04043879e39f200bc1af009a03b42648043002e212405583cf1cfa0b820d3c36916d6069c5d145a589c2243a0d7c3fd009a23f42d281ae94930d7c52449e587d644ba4d3c39b122f099458047e793ca0d9454c45a58e1e1bc43f389a70b4a31145458835871a08f448b45a58de210c40768ad10b4a20ae4b48a7a8b4b1a8c0c0838d105643940be8e050b470d7c52741818ab6138438786f1221223ec432885f05e6214c3f587f91f0a13f42b790e5024a168c2d2868503021d7441a4ad189c21c3c37889bd14fe30a42cd838d0ab6219442f87eb0ff213f4872812302fa3ffa4d3cc1b12d229da3f3c981160e2bc458c8afd09c2156c4d38acb1ed2166c38e86db0fce20ae73087fc8fcf156c57890f91eb210c48728ef302fa2ba47b5838306fe0a7c7b3839f22fa439c255882b21da214c3f349a787d615de2bb87ed09f506be47e804d0de210c40d789a714ca2e8c4b4c38d12d1269e4d3870f0de20e1c1b49107053e217c3fc835b21ca2d740be9092934f2e441b48c24835f1c3c3788a43160e2bc455b8b19071223ec66b885f053e0c843fc81ae934b1154072845700620adc071870f0de2023c21889a5134e26a41c3885f0ff243940be90951edd02ce6228a8b01662f5a4d4c70f14ca2e8c5b58963871a258a4d3cb91177e306c53b8387016526965218ab70712221a47ec04d126a23f422a4977a40e0a9c72b48fd802e010c90346d186da27ba1fec97707fa01343688b13071e04ac0ca86f1184223f4628871109c208548dd8c30916b132422a46d1832a0ff445a804d12ee2c4c09586f1184230fc5438711047a21943cf87eb07d21b424bbc04d032a005c07648fd8de2308461f8b1317a61c44270812b07d641521fec3fd032a013447e801712ee269c1c789a9071e269462249a9948a29fa4d3c195134e08567288214934f10c44b5c38f02561c3c37889a710be1fe41af896b16a6306c8998e04934f1c3c3788a77236629ea4bbc977173a0ff24d2c23d07d2269a4c9c101015925de1fe838f148a46024b3c32107063cb40c948fd809a03b244bc8fb203230ea10ac459003e164c72c8215015920be36a86d70c6d1ad625586b487fb065402680ed002e2c1c32a8a4485a3164c59641afa2660e0a076c93508a9026e0c99167070101360268bf301da19dc33a809b009a06bc4d542cf8a46375a0d7c1af071e1bcc076804d17d625a433b8a6e835f03b433b8675013601345188947157225dc1c8809315a21bbc33a8ab90862211c3ec930081671c3c4b1404d81da19d433b8431013601344e186750cee30fc0598a8717a60e3c09589a48167251c4c9404d88621c3c4178897071a259c4b180ed0cee19d404d89bd12ce20bc44b80ed0cee19d404d80b3009a1c6c049812b071a1c3c37888dd0862211c4258d8b0f221f643b5817d08ca) (ReplayFast.packedGroup 6 0x3648df4c03980615642af8e549cc73b7c73985cd1dc9398665f837c9cb7008c11982b101cd300e72d855d1805396e5ec855717c53966036806b02ed395e045802913f1300e2a78c029cab154c5ed4e538abe154c5734e2d946a0e245544e2b94660e245534e1595e21684574436186c22ad26fdcab70712290a6fcca3d07122ac26f9c9d907122722368c6d1156d37961bf8381011a32fa6dbc08b011a0e026c9ccbf0066362e0c489f899af29d48048a70997f0c9c1948032996b022c04481be996312fc77b4c938e221c3c60f4a278866289a62bc9fb06ce2ca2624d03f09092f0e1c38bc2987b217c3fc8efe98730d7c4724c0b879e114a513c5a1144e3bca600c38717ff0e345324bfb9c0a456c0be8f6720122424384870718152d1e09b8ff6968b1c1c7fd4b418736242259ac39b23712c0631e8639158b12bc2074a7f81c207ac7b74a6b86be2d123d9c35f169515d60be85748f1f0c8458042d3861a1e3c3d982cd05a60a7c048837d03820e4c0f683b8945f0e6c8ad870914d526e63888c2092fb048c0f681ba92db0e3454348c7847a0e347a145a58e2216923b6d26f10823bda233c09319250f6e019832725ad0efe1cd83be843b1fd43fe420d82fa38120d6c2ed1f31005e00b81ad041a08740128b12843b08741ed81ad08aa12ac24f896a87bb3b14768841d1b6d0f6e0128c51043a00940d684570062115407282b707ba0f6c01784ab01c63d6400b84310eda456c5a38b35032627e451786e11682119c37987110e56217c42887f91de6231c2a5853f1825231e7c28c488edb08740d68a7e8ecf0e1c1c68a5e835b005c2c584e70b0205f444480250dea10c410e871d0cee06b44be8ac5147a232c4a38391118d06b637a858b0e3a19dc44481ad08cf0e3c1c6896c835b22244e1858b09ce16040be86f50b161c7433b84e708622f4c3798a87187e024c11e81ad0246145c1f0846713721f643638846835b1bcc0d687670eda1e7c38a8be78d960cd25e3c38d14b92f0e1c68a58973b0e342bec23d0af91dae2c5876a842b2d2c1ad8b9a841b16441069316804b08540128b18965b1bd485e4025804a087422a84ab093e25ac59646cf8f3e1b3c19a4b3588ae0f6c1e789a0965b085462286f312d22a2a580ca6b06f92b461c3838d14c52b0638385fb0dd12a668868b988e8345bc5c74215804a087422b83cf07b61d0400b89a108aa12ac24f896b160e290c10a898094ff115c1e783db005e00c422a80e5002e0adc4d080e301ca026a44bc6e30dbe225a523c36d13bd259e1908967022a0e0a51ccaaf071228ea51bca3707122aaa517c9f90dc219040c08f6706020e024fcc38306fe0bf415b49d199ae2ada3a0c025002e1d040d5845508ae0f3c1ed89d10e3624d24e8c51724d214424d2c35f06d627e23a0c025043a115c1e783db0e82005c92989a18b3204dc28b49738abe181c47dcf070e19237611e89d091a30c84450489784d219023a0c6ed004a10c40ca838f0e8217cc10e845508ae0394071802f01360a7c6f4476b8cea3e223a0c0251eb2005c10e845508ae1d042c88b9c8e83065407180e5005e026c14f83dd07b612ac37a843100620e3c37688970e823a6c38281808e8306547408c2903e23c4210ec01703571bd433a909683531b941be40258e1e005c37a843109ce162c444858102fa1c7433b867503520094465897f1592290446888c6804b06a400b84e70b16009437a871d0cee222438784310de606ac4b789bb071a08f42f9886511f6087414f831b22b626220d5c1a9002e06ac37a858b0e3a19dc54541ab802e06a407881aa8afb219410ec79f10320cd4580860883570e3c379858b0dea1c7433a86770e1e29f45e38093178e10c40938567184e12e497b41a9802e22240d589810356005c273858b0b021bd438e86750cee05f43878431035219d433b8a43042b0e4456585f30dda1c3c0facc3d10c906a63768a39148e2b041c881a88357005c0d5858b0dea1c7433b88890dda2b420d5c025002e0e3c37684e70b16160437a871d0cea49b433b817d11ba1c3c21881ab042a15f437681f4842b1bd438e8677071e1bb444b829f22b607d64b485a283572f244638a7e8353211c38a87d90eda2cb2093c58b09ce2a6204cc35f1661009600b8889145e139c2c5858103ea06a437981ab004a08545d984310b162224273858112e6116c0d7817d013229e4078c6f312d10266379870f10ca212c88488fb10321dac17990eb10ea048c09385130a2e152c1f08de7231a03c411e821d0e820262012c1ab002e222451784e70b1616040fa81a9035e1bcc3878025134225bc11e886510320f9c8c64025802e139c2c588890b0206ac2f98a2f03ea06a4218802516d22cd45314025802e139c2c588890b0200940d585f3145e07d40d48431134a29e45e18b35847a024c1f389b8934b139c2c5858102fa269257fc35b149906ae0fa8c44835305f438784311196290414b8aff12e625fc5828ab511961c3c57d8865109648540f888190ed606a40d581230586145c1f0918c95ff25fc55a817d004a2b2457d809310961dac8754abf8e0a1ba20faca2f03ea0da45d186ed12d2299254cc511226226661e79112918f212c049876b0fb62cb20fac01711122604517801711120a5c273858b0b0207d455b858b118e2bf44b9c4c9262d))))) (q (q (q (ReplayFast.packedGroup 6 0x44346124b41951208f458a4aff853e2e3210ec21d17f230945469142906720cc4664af7840e0052571c5c5098e17b2568cfe1002925de264897694eb061453f4a5191fa3142526cf7f10bd23f660b88fd17f1292611e8b18945f441c8ed497d81a617124b6ce57002a062c4fc820b0046039c21f85af110120d637788471036243c8c68bf0906738e447f457d89c2138c5ed42c18cfe0b02106c4cb0986039a00ac57d166a0054106887d160d168e1b48b068afb083400a83eda3022c1a106cc45002b0054190820d07da37bc57b43ed8afa20cc2d18599041a005419083190dce0fb45244833841a005457d86e70b46166453c831907d9168e41a820d002a0c842be80f1149115f657e820d802a08342be85a3041a31422d1c321169915f6589820d9f6a083400a832116550fb62f9870f0dde2e72106c8351eea20d42cc85f30e1e005419083190dce1bbc106914d0afa29345388a750e06138c41987fd07da335a2bec6ef002a0c64190870f0be620d410686e7229a15f42cc8b9c8afb166454f8ae70e062bbc27188330ffa40241f6c17d026e3ffa106c20d002a0c842d1820d15a220d42cc85f30e1e005418c86e70dde15f2106c0150dce0fb48a68aee802b00541068c3092871c3c61e48e18dc613a4580482b8e0a1ba4400c5f925a9083610680150dde20aa37bc5fb04be18f210ec6f704391e562ab8ade87c70fbc28b420d802a2bf206ec1230f2900564a188e101ba0f8c00a8f75216e2a1c38886ef071a0d7c4258801182640241068b58928723841f18fb501e2250a470cfb511c1248e7ba8ae291c323844918f751ca5248e73988e191c203741f1871115d2300437d8f8281bb23841f1855f07c6005406e8af114ee30845fe823d0df63c1a470cf7500291bde0c584ed0ed2163c1bf89f90b0a16e42db83a5004600c44708452843b062c10e876887c720d47ba83e30dee248c702817d0e221bbc60b8b191e122a2a491c6f707c62f0c4918b1902fa305c2b584e31685248e2b58f5d06fe0e0c2dd8c1716322a2c5ae839f1ece168411e815b1cf60cf472246f787c62c6438888350dee05f458c8ad10e221bbc42f87f92012305a3cac3e10a311bde56885990dde0e0c545829f0e2a1e54491809123c9168e57f8a6287db1c4441a86f50dde2c445208ab515ce3dbc2d084e31e1a2b246c5913f162908c672b818b1eba27e41c18f6704610f8e41a8f75106a0374612421d8b723fea06ec4e72299005641a86ed12fa03742ad8a51137200541cd821d184225b4395885f10a21fe47c28bfa843b0054702817d22b63d9c1cd855b043a29dc2708a2f069e2d04539813f0dee43ea10ec0151c0a05f48ad8f670736156c376896915e21384517834f16823854574813f0dee087200acd911372156c37681950be6168c4b48af111a6235c5508ec509c21bf4428884f0aee1c943f483e307da0052528c83501ba25f472b818b1c0a0e0c7ae89f91ece08c45288d9196b20d7c5894a51a29a137487245a38b46290a4fec9ef06be27f206ecbf301ba2b6a4bec8350dda25f44dc8f6b1802294494b4b2b93a20d7c1b48b2a92fb20d494a88351ed6156c0c58383053e163c376870f180221946c887eb0862161444084dd0b3e25f2600cc011bf53dae5bd8e5b86d22b6a41acc45106a2a2a118c18b070608c4018837f073e163c3b484ed0b6e161472d8f6b08a520d65fc86ef0e5e2c6441a8c50a35b2c645d9835b16b91d063a08b689f5f1c247c34f6f95a23dba590c675090d2a6654c8afa952b2c841b48a9496432c845544e0194c62bfc5204dff9bfe2c426efcfaf16291d067008ac88e771d0457746a98f6e1cea160c6ef05821cac42f9105107e209c35482bb22b90b066ef883f102e20a48ed82c122b92e365c6915ca34303f435282ed1f2d2d0e64986ef168617cc5428f09183d2d0e5a1838d19ae46b45264b4390ca212c8d0880120122d0a8d6d1a10ff93c1e3868f0723b5362e33a8f0e930b1fc44274571847a261210ec21d0ae11ffe3ff8462978700b46c54a37978628da053c0a72575237611d88dca3430c6c3818832a2671564899480d903220324c2c985148525b64b68b12a30712f47be4ddf8be61aa415e82c71bbe45728b7c969156d3c261c68f092011459e37788f4a2bb17cc329514fa34227e28a6c58f031644542c28a7f1cd9450e1f485a4a26712fc9305025897e4864812510d87d213842bb5109908e17cc8e3510790320b4a87dc5a12012087610e8526a1f308f48ab50eb8866118a873c3e9071a1692872c5591169434685d8416a17b1bbc8825093a18a182a834c5430a8a12b42e050558976118a821c0d30b8540fe07184d2a03312a422a500389de1ba27bfc7f90ae125f627e897d1efd3fee1c1914d06fd3fde18686a89edf0e2455a472f8e1e314218fc5d110161fa4900431d8952114a097c6fb0e5e3d8200ac4fd063e0c7400a812e9ed30d6c5c34b678d8a243a4dcc70f13712a365688ab5071229024ebc9d706c62d9a4ebc9d706da2a327a9c55f17c93c462ac8b489d8b34a43864ea796720d7450d49f386d60d7c4f94e818abe2dba739cc5715f6156456c4c578abe15745674b338aba2cca506cc5706b60d7450649f186d20dac1af89f094ff035453f4a0186d20dac5004e6d8952170a732c30d22793956044808f0196) (ReplayFast.packedGroup 6 0x3f5e30791971fae0962872c77f0e6e432e03b800504a943260419194a1231bbc395503f8dde46a21fac05b07e93fce0848ff2a03f159c95243b987120c341dc50198ace4c2a0f8c1f10ba506e602b805b0371400e044808f09093ffe045808f0b093e464538dba82af055c2a28e570a853dfe0a583549eef0a2c1aa4f6f8dbe1b840904eb5997e00cc098818909e23ad27a9c70704ca2c0207fc0ff01613cbe0b781c09d473a8c5bc4e07842a381a491c58f12453cb603d8c0e9e230d8c1b48aa09e1b097411946318c621ba2784c4e109fd248e4918585219607940734ec5893e134a599c7070c79296e5998a5a9d6f166409b8cb49d6b05340904eb386423eba37fc70920050d8637f83609d47153c5c349ff93fe2b224cfc99f15453a3e34686b8843b157410e4e838abe278a740c137240939fe2018c169c171a243334e03811e3a026fbc1eb06fd0b0e6fb8ea31c160b0c7414df79bee0aec1648e029bef37dc15f8e7e9c373a3c70d82c91d6d3a5e25185c29d27411c2c14e8b819e40fa740c3cf006539ee08781429cdf24d422c4af795ee2f5a735c4af0a912cce2af8b3292fb033c4be4e5b860a1a8272bc4ad0821394e29191949c8b110c23e4d9f9b3e3acc20e8eb48afb0c742c243fd8afa0ff45ef4187830e1602607c6bd181e1ada50fca1b0ab2287a71cca1f0972284a718c70717fa1ba26fec3cd249537ee49d81709bf328741b38b869bdf291c5538d9386d6280a507ca01141e2a926c8c11b0dd1362e3848e9697fb0c8c5fe4cd7a48e1ae261ec057203d30e653c855914d930660f48178981f12942694bfd864a00ca5e1c4a309a52e560d981b502f52e0e0339298948f0da45234b4d8972175a4a5cc2508662f5a48acbc50866306247ec91511f91b46368894b14560d9c5d94b439ce60da45064a05940a2c762ae8f529623054c5da854109de104257bc3e517f12bbe05591ec95ab054c1a74ad18dce0d4253fd12b0ad1297e7398a0d06d20d6c52dcf11167128365068b790ab22e62506c55d1d0128165fc8559186d27c650d836715b1275e0ef85c292d3080c885431f8de20c7a368c6d1163125262cd90c89247163c2bf4915a33228145cc48fd95f6278c1b68aaa8f1f027c0de43618df2303a169c2d306c11806339871c86c328341b042d393e2275a0fecc3911a906c61ce90908277027c16f402395a204ec2a580150b2a008c2648b4c804704ec2a58601004606c40fe82d312460da42ab8b8285a704ec2a5860103fa008c00a83210b2a1d9c16941fd8276152c300802303621e3c0fe41b18dea0c8472b80150b2a06c23c7c78f0ed122862ab8ae48f1f0da445047698aae2e220d8d1e109ca1c248a79263030a06c461e83a50f1d008e48a802314be23f4542402382762454011855d0ed22dd2011c915189e005409d854b0c02008c4dc89150ece2eac1908e570dde16541868949162208f44238791059a0a7c796837d07260e9471881ed1879245609d89150aba3daa48acbf9027618042a58a8d004626e452d420b9bfa2c4a0fec9691515008e1908015031607f4105838313f20dfc2618023122925a63778969163107f60c5838313f207f4158896c912f225c79b4a758906225e797843d1e75180609d8601112d248e2ab89228c0300542a586009143155c7ba8ae8912f46b409d86578aba2c7222bcb9515e108762ab8b6c83fb005453f81fd0bd504ee568813a804b4064012413b8276087456a8457002a165432b91210a320f844448851102e48949378a8691131c341b48e6a8caf04dc10e46018b2a3dd409b820717fa458c0dd445795aa04ec10e8b13002a16542f981372242146471383e124590f6e14f86568277087400a859515aa2d0c09d42318316161209dc21d1eea087437a80150276362c44b8ad5040e00542ca85e70bda29d426385c482772b5410e86f5002a165457b83211cae2f0c44491e109ca08c438488a1027614448a7926307a20f6c30081850362418434b91a306fa0e9461e845718a22bbc18cc319163130f610685ec9113222410e867b0dea2fea60fc6df0a212fee00a8a2f8b2a1c7244bc01509ce062c4fc803117f5222657b8321151a2b5410e80150b2a2224169ca851622313c5d5823d026e146416983e1103249ba444c21d15ee0c844448e5715aa00542ca8137040e4a9428c81bb0382253c27483f108ee06140508d930bd617147c884b1112e191441d807d04ba0a5411a8a2e911300540c5888906fe27e41c1820b14ea16bc011917c95ef087456a8f75002a165457b8f7722c62ff609b81748ecf1d9c6fc4bfb8b2a22248a585848caf10c432b4bb19cde2c425d6c23d0476274a5cec64b0c6d2d3610385ec96871b9c87e4aef9cfe3a2c3278e9295ab00542b3821c94a30f342094a3d898e133c8c54a2f95162ecc1c48a8b18a628bc5d9421d95a2087451e8e5b24fe29441b48a4294a30e245224a3d975a2994377916e91fb0da451e483597620da458b476986d22b5218cc23d1515087610e8015063208c45fc8769106a2a148738c1e906b00541188b428ed32c448868aee86330c8418c876917f21cbc47e8a8518220e3411e84df07d220d23b4c6ef15b22c445738a9f0e1e17cc26f87030e4a205491342318b5a1da210eca51043a08c45a68bf1150a307c8738b10969b08741188bf91687)) (q (ReplayFast.packedGroup 6 0x349204bc275007e29d493580970dea01dc215842301d6357c6a6931b1939025e9358a75012e4c8e2118d4c812f1ccc39e81230a9605dc159803f14ea4c740bd86d50dea1b641f9845b0aba10ac2118d5f08ee3ca464e853f01d6025c0ca9318a6431cc403b526b8246152c9354a758a96048c53a8c7524d713e498e81769fab028c1714a758dea0fcc7ea8c6b19020acc2a5812302ee05ec1988e7304224c7c9828a7500ae49aa53ac1db0c8a29d4941c627052529d637a83f325061c6436b86d50e2e1b6429f8f290b5a16cc53a80e70d2a098c876531fa1d22b9a7eac2b31902191430682750a96048c38c86d70daa1bd438b828d02ee05ec6368c7100da076c174931d09f231d41f9805d20360fe463b8641078a0f3c63c8493080a1f047ce8fd31faa31bc7f98482a63b1bd488f815321d22f6a98dc47707e53f5602a82551fa608647ea8c6e807f1bd401a8039007e011c63a8c6107e649ae80d847718ee107c63d509b88ee436a5a8cb05025626ea51ecb5116092436981887a85674c247c782b288ab1c6410085b50bcd0ace2a58a3d26061154984890d02461b6c38b885b06fe0df415985b50b6616b407382ff054e1ae426485df02ea426c867804b02f50ace36d885b0e321b5436c85430bce17940a8814d040e452c0c982b3002e15fa571cae30bcd43a637a821d06d215745664a3d8dea305c2ae8bdc91830da4460445588aa1b54935854b261220cc48687190db61c5c42d83a5147a039c2f290c189621ae232bc8330daa1b6c36c9303176a3e1c2d983012315115637a865708a920ce38c820103d6179a22ad309121a152c09187190dae1bd438b891d106643042f385ed1e7207ac26384c921d21adc8be83f30602190c0ba866720ee115498d86f515ed4c6e38b86d70cce349468a8d4f1a9a356c327860f188d4306103820121824c6698c8ae6a1831b5c36a86db0e2e1b641d48ffb06f20c1433386b90bbe150c00b90c121694c6637a8bdb025626ba5f4c6f50dd644145f45317936a04ac5f1514ba60e4c0c36a86d92296039a486c54b262e1c64267890ca62f4c5403d854b02461bd460192cd14bd30e637a8e73187208f4613cbe90ab2309a5f0c55d17c14c5610783c29f371c6436b86f50e2e023400c802b0112023c06580d91f3619ac1fc8c4909a54c4e257853e97c3157c5f0531180a2406a987c6f520354c3638b84a30d794b064b480e703ca4b02984c6f514094c1e36a86d903be076c2a14e77840a05ea48ec1230e321bd465a8e7712394c1636d885aa6071b5436c806d00e215125ecc6f517da04ac58549ad84c20a6a486c2110bd922fe37a89ad15be04ac5ec487b8dea243443d812b117d4c0637a8b6d154e04ac4c852ff8c823e2c1a086e8a5fb14ac79e4f8b86023e2a97dd12f166d4be633e91d0a0cb007483252f780a602d297acfa5078522062238880a5e712c425490d29bef07946fb52e587620bac7a45227a4420a149134fc389ce0c840c88fc2a5b7139496cc70902a615127b1c6fb0b423d8a07fc71b05bd012e02580fea21f139488752d7a3c216442b092d580b614428ecc4e323b14b360a98176929317dc4a452c58b32145a85cc4c921714b0e34490d2a55f0ce49574ff3811a0bfc7f952c18e3206ea957c2f504b12b4636f8ad0a54b0c04135529f8942105294cc265052939362cb85189bd7179408485e69bc337840ce81971bd537866f081a31c9938960838f130056039c1d083ba9c47388c0cc8e24a52f373420d8dce88ab07a422a84530b5a00bc0ad527f944627b411e89d2846f08dc11c8b04a44300ec9105273860a1a72936c27f21c910060348401102549a601583f6a4c704440a152618c4209b2929c56b0325490e1e983f6a44f40541874fe99fd201da910c28500ed48563b981f6a42708f48d44c0b893e302a900c01b24011c861778720a41337246e187851b8d480601783f6a00b071c8028f9ea3ff021417382bb1f3147be306821b04a93c5e0f48f16a3db08a417d826aa3cb129c1ea841680270034009824ea38f127424885d0a37f127434347218e424aba8ddc67705b946e622390dc963706c41de4a8fa3722c6c1b48a8ea3730d8c1af8aa2a36b054c0bc47f78d161fda2e9c5a10ba546ae8d58bfd1f5d46ce02e824ca35717e4205863ca3531bbc8d586c30d823f92420c6a7108218128ccc3e90aba465647d860aa30317dc31c516f926a1a2c33243a383fe0e8c1dd515b889e15fa705c303052920b62f9881b105a382c303504ba09619428a6c05d1c054426377910886670ccc27f4b5596aa2e9c1ad8b0aa2974364250853ea2930acc1538014a287189c2df50b3867a42ca3aac10700d607ac3aa513f811a0bec073510d822e21ba831c1d520c5442e08385db178536263308d8891c70d54471494f8b164b62490c7e90f89240e2fb8d9c91cb152c8a9892091ab253c472890306d22352883c4310cc9239646a894f00de01b41af88e507360d3a87ec6e50dba0d5287dd1b50e1943d640b882922ae382e8ae8235053e0b726f8c6770d6d367633990f480c336740304875871621d2492cdf1124924ce1768932920b0cf448249498cde382a14bc0ab129108c62c78230835f06bc14b472981de1ca2451c6711145232e2c591488f7f1bcc465448180ca1efa23fc4810e3611fa873c33925b5) (q (ReplayFast.packedGroup 6 0x23e401f8717008a1af44f58a9d9afa05bc54882350539011647c8ae906c623e436a86db008a2a747358f86808b3c4438b86b90cfa07f453f836306da23e436a86db1f0e054c88e806f04c20a341478c8b16e201145f48c7119924c745da807696e331ac98e8b7097d31c5c1718c5d021e05147a58737258e2fa46304c8b83ba022408080df21bd317638b82e319162fa61648a4296e331ac5f48cc494ff1b5436d871705a619243258f870c421ae247cc36906be07f436a86db0dea29fc5bf8b2311f22dc47c3911d02560c044ca820318b929fe01f832f066246a24d8c6d50db639ac1aa43a1888219920fec9b1077a07741d586d50db6084c10781fd1f0e054c1d0806f1c1e1b5436d8f8703ba00fc38c86f50db2317404580290032009c015808f01b2411c53f924b0c66189c7fa8d8498bb1b5436d8f8700de054c0ee803f0e2e039c6c980df0d7239ac7fa41fd93621b5436c81fd02de058c2a18df90a8907f638b81fd0cfa1ae401f83ab1fea192c13a864518ba05946b88d3918fa03f47534c5d8c1a317469b8c7119924ba42108d110c4e34ca62ec60d04ea00fc1768ffd18ba31ec668931d210e4ba439887391a361d44393828d255e0c3c68186fd058e3e0a7fec2ed09221a9449987970f921a127facd7d1a7a35d40b780fd19020a24753d087202a24ca735c64b04ca19126fcc20f077a01c425693050361103636a86d91ff907f64d886db03fa216c1de820f0362037e01f86d50db2037c2068d7f1e724c4a206c71702ca05bc6c98c830d7236146bc8645081a10846b44d9381be1b5436c8f391cd52f7632086449363081437a8ae917ba04ac4d84ccb897e2b92663c60d04ea1b5436d833704ca34741aa82e904b2058c7d68c7d0e62421a649c2651fea0d525f4d087176b043c7d18144952335d46858c81146310842138be91ac928562108d6492b72c546be8d75097e159457d48e5942a239409589f306d608144ad49f3840a4c62472cdf906d2364a45fc41d1aa513e627c8d13067a332a32bc6d50db60b4c7c3806f223a195c4728bb490f710846b044f986760ce4663403f8246152c01f84f924d621ec45f88e51926054c51849dd8dea27747538ad893bb1bd44f986f515220d944ee4c938246152c4728bb5041e4c1c7078a318dea39cc6498a309c1f1b5436c85430a8a12b438c86db223a0e840738fff20d12ed698382d3042e054c082817691cb1c6436a86db0db232d4102820305a6054c88e8f87176a151418084ad258122fe93584f9007e285470788bf040a23f42ad8df8917f00fc50a926b117d21ee935854b0db24c0c43d88e51251383e37a8e0f159922fe45f855b26314c7e2bd8f32a63b03dc07a8d36a613405418b4a178abe285a957c10f028949ae27c8211042600fc2a586db24d60b4c32b911ca4d713e41038213007e4c64523930089f3152c09184f902f5483e58289ed04722902874c469241e182a27cc12309f243a250ac6f5142a2f6c1b58acca1d3152c0ba83c3263928c652d835d06be286a27cc03f0a96048c38c84f90ae6070464985ed1e3633ac27c854b02461c6438b8573121a070464985ed1e3633f45188c9a9cef068c4aa4c938dea39cc09585590aba26d2518c1a305c62552486c04f0496088c12387170ae60b7a159c6f5146100fe01f82b30db61bd44868c9300f63e3c7398c031cee19143138fcd1f5e0f0c52d8163066233dc19e8cc49cef324c7c78079261e355c78e84251ae9324e2a5812302f6084c9844be99aae01749874a3197d22fc2486c03f121a28c41e1490d807e0acc2a581230dae1b5437a86d91cee05ec4868213041e39cc60183310a7e4c14794883b0c8a0ef479c90ed051a2d466358b0f99fe10846814a318a961b5437a86d911eb084c0b18545180500fe36b86d5007e28c4147807924d64c3c15986450c8219f403d8fcd0dea0fe401583f307c201ac2a587190db61bac36c8b5121d2058c9578faf0a7e054452f8a3d0b6616b407385ed05fe1a54259847705b6324c5468f4311ea47441988b0ea55f1bd41f9854b02461c6460193190bda11dc86750e9807e01e4935930f0a96048c36a86f50db205d42a28c03040e4c625a8c54b0daa1b64874855d263a1512518c03f00f249ac98786f507e60f8438b8d65083e35d423b8ca916a20a2c6858d3d05c60cc41648a310aba29025a8cca918be048c38c86d70daa1bac31e92af02c64c7467981c10aba068c4928b5120ba26fa957cd1f0a961b5436d86d919aa15141aa833d21d22cf2935c03f00f601ac159854b02461c6436a86db0dea1c5c9358d5709f2106c212931d223e35946ba817506aa3c7425084d504020984801820ca4d700fc03d86f51f9a0a3c957926b06622a942ae8ab4a55f1b5436d86f519fa13e498e8355223d49ae9358331263d49ae36d86f51f5e49ac27c911ea4d71bd468a8d310662447c1db855d19d62a7c0b1833d19993496214842b1aa129d617b82e91a7d025e10d82e904a900fe53a82b3007e09d42a581230e321bd40bb817b00da49ac98e8559012e1574215891d1a4a4c3c83a805d255e179468183311ce54abe987805d02ee05ec0ed806d0942042478f80e704c60a4a692cd571aa21914313861f09423ca4084860d1a2a356c6aa849d1a4a1dfc7d688050e6201dc05c85a89a4b4abc7e98d412436) (ReplayFast.packedGroup 6 0x10847614941883210746da452f92822c1a294c52f0a521ba234cc69904e1316e2f8861498b331c41d88c728d331a6414e4c0796f2266c0958ab497d314f4374415982b22f663848542830f163c0c34bb58b3611f25bfc22104952dc60e38521028d2d5e00f84109647043c391487b90f635c2582c1530ad12afe24e8812953f36146b2860f1a3d2a76029813c9523015c37a913694ff201c3424a658dea4c6a523c05b027928f628d85c70ad1285637a84c71805280e028807c9403127443549f3827a318a4f8c057261d278e179917e93a30e2c6f349bb8d1246024d8c38303c60df22f0c5e11f492626372865f0705256e2e088f901cd256611e8a64929b27641658a06927b1bcc90648eb884210646d548e980620fe245ec4e5157d22e645c836911d1227647588bc913322641b4889c91e70da44794929811e023483c491d8b1a477447c491b897a175a475c36911d523fe26f855109f923ee044808d202523e606c80d5011e022c74948e38ce64232466c6791e1d1b8637086e50c6d220e132829a90b7024c23447f78dc24baa3ddc5c30b12161232bc0cb214115e6190885a86e3036406b808f011a47aa1b3c85d0f762292169c4ed0b0d07f637d81f991f64892096c03303223792094c43f0b5e15fa092c3910e5501fe3208f3d0cc901160fe812906d60da402281230e321bd41e1807f1402280c09582d30382256203fc04502461c641e181fd02520da401f832f06620d7c1b3930103821bd45b6812b024a04b45bf836b07d20dc403f8d5719d634c407c8d53052215a463a85c71fd207e203fc7190382015437a83f307f24564018807e86e31bd467c8ce31a0e340c67e80fd0ad2015c98785c719fe40142108cc502ce31aa1b3c3c306ce46a4591412983fa0cc4197804502461c6437a871702520f0c5c38ba116f2220c0958b991336070416983e906ce0dc402a85791aa244e41fc803100fe2bbc1f945798e32070402a86f507862de45d083e90e2e12e425f8b69175e456435e807f052200b4018817112760fe44a643718dea2de45d083e918b63d0a1b3c579119a342a169c2d302a615cc0b84129825207f41b38331008a0dc43fb803f0cae048c38c86f5119a2f6c6039319143a07041f4805511c6037c21088e5076e33ac80d8cec91cb1bd4698901b1a65238e36a86db02ce3dda466c6d50db63e1c0a98171051624323fbccf9076e338a094c1fd06b60eac198832f008a1bd438b8b3d223e28f44418b4907d204a41b884bf16b61ae43fb8c591e8507f60fe8b1891071c6481747f7876e1734697878d1a75195e69c83b719e107f65748045007e0f0c09187190e2e07f4169815302e224342b98a7f1a1607041718ca91cee33ca0fec3c30e2e195c35e8d3d19e635d46be83b70aca07f455946578af20f0c4e845798daa1b6c7c38153051e05c21b8ccef076e34da10acc81142a35d2094c3af075a339a06fcc69076e31c2022c0df11ca011401f86f5163204a45fa812b138a08145d789b11bbd04a601f804511ca23e406f8b19066204a40b781650aca26c4322864b0c1a0dc42bc8205097e08522bcc6f5097e4c5a1b8cc7b1a06334414692e91a3504a601f804511ca23e458c8331123a048c36d8d711a724c1c9818d070d4a35fc1b8857902520ef488e8d490cae2ca419c828d1a3915e637a8203041e2de4095899a86e323e49819307007e011458c891d02460eac1ad837111c604a40958203020a4b344c442b3a01615e206fc8f9008a247438b86b90566233406f83bd041e07fc094c3051e72039c257840c81bf00fc02288e511f20acc0948ab50dea2b6458287170d720fa453f864301be0dc40b287f681bf011447c82b3119a1c5c35c867d123a077418280df01cd1fde5828b0b0be21bd456c867d0db6447454f87010fed04a655a86f515b22c1438b86b90cfa1b6c101897f14fe190c1f4812917b244742f88a9f0e020dc40b287f789f20944309912f10450dc669c83ad1a9104a637a8ad9040625fc09482110202041407480d3019e034458287170d720fa453f82750c861fdc03b87370f523f7c1b847f78e321bd438b8c6118ea06741f985bf18ce120c206857b25c10ace02286f51106246c198832f0e2e1ae448e88e30fee0aca471c33111f2239402286d50db61bd45bc911f06b60d9c47f89f091071c5c35c88f9008a247436a86db0256220c49e89bb040608140fd8a3d1f0e054c88e83031b26462a441c331065e1bac882812b06621c5c35c88f911ca011448e86d50db6238c44189c10fee266c1ad83671312257c47fcf8702a60a341478b708fef0ef410781ff0fed238e38b86b90dae0814471835b11fe256c5d548e384061b5436d892913c625a4820806f11c5278e36d87171d1e0c0c7d78b5692531b6434584af096244ac5ab48f9808a247436b86eb0e2e2b9c603931912520cbc1989105182223e44adce8f22de25a247cc04515ce27cc5c3835b167a239401f89b091cb011436a86db11f22b9c603832f066223944f98b8706b62cf44ad8c931819256e375915718be3d0247cc7170d7a011401f895b066235f40b78a9083fb12fc555404591f207f455b803f008a1a8c4f18f111363192c32289b102ca35c469c80fd198d278e022836d11f2278c54e8a4693c700fc54e8d7d1aea12fc2b289e2953b00fc54e404586da)))) (q (q (ReplayFast.packedGroup 6 0x3ff48c2528f8ea24a2419b8347028e36f2944cef524d718846ec5241a48236f2930c1eb0cc21eee3dd85c49fd31e046e24ea3884a3752717c51b05ee38bc6ec905725da370a717c77f1e960cf40a34c938c4e45b42084945866e0d1c7d98dbc8b5710842118dd30bb637522d3cdd70b4e14746ea841d084216ac6e68dd30ace132c1f946819026002c12945ab9bae169c28e8dd502ca37047d6806d00c603a420e8421080637346e98dd91b92324c14483b71ba238bc2358dcb077613447c9888d0c8625122d3cdd700da018c07485a7084246146e085ab1b92072c6e880871d923e4c174917f1b95169e6eb88030b8e08446e081cb0b4e15ac1088dc10396018c07480d3083a10846e68dd31e2a133c6e48dd1010e3b246498f9305da18346e587471bb516ae3e4880300da034c20e84211b9a374c6ec83cf1e2a11ac26886b11b9215ac22986a31bb619342d582ed1b961a041a3860f1b89324e0f6807302f603a406980cf190e37240858c931b9e14c494f840f005e0f5c0ad91751f520d141748dc4992707b4039810b096637241db828902f6018c04380e9190a322424983cb083a37646da87310e6e1ee47d687b70ee6101428d8f931b9638bc8b18dbf192607146eb81f703e616840cd920b086938be19b83471d46371471782589f27072417588129b6b372414481ed00e6042c0bd80e92596488401a80051b863d0492b8dc504420a3412542f1810a0bc47ec40bd8c9a4822036c06d1b0e02f46ea8db50846373a6dac153091210540a9806d1f26374c6c38db51bb6125c7f48dd0817b01b46c3848902a602f46e9848d1b9e483683f8343884e373205ec06d1b0e02f4063848902a6053c7d48dcf09320d0c6eb4fa9866e321c83f929f081e37343068707217600f41a28dc505023ea2036c16700d93fa60a9920d1bae3fa4039848902a6053c92e834302f549760b2924d88463752906c4991fd13a8e1a38dc502a6053c0b2816723d637046c38dd7241a126424a8ea2a41b375c0e5828101e6483291ac2e91b9148362528305066e37241748e8f0c1a3764358869ea3d712941a1c5db0b8501b60a98c8702c647ac6e9806d1b960d0c1a5920d1b9e126c6fc83051bb5483685d8f12a3d7054c7c9c48d09163a8e6e78f3d1ba101b6036877d820e05ea036c17b1b82054c0a5814f00da0cdc06284891baa0ebc7128dcf0926126424d8dd11bae376c04780e706060bfc6e28dc71b92087c13e8f930efa06544378dbe9c4b389478992d3249a0874751517787a245da18ac06f190e488403b8dc3006a088401e803307a23732124c0690916021c07d8419083e37346ea80511b9245a48c088130ede1e5c88684bf076e0c5c18a827d05060ae46e282491b8546060e381671b7945fe1a38dc4a20b44146eb5139810e37646e491691ffa370407d848d00d2072c4099138a2d30b9417382e905da371c6e28ddb04520a3c93051399ffa37042e681cb1b9203ec88f513785d2123403480fd096212ac6eb8dd1010e3ff46e081cb0b9a204c88fc76f221b0edc0fb51058a4614746de90c782ce3752850c15b1b79423e8b480d300621044846c6271bb102e614180b89bf312646fc8dd6a05f107c6e9502b9ffa374a05cc0b91b8a40ac2118d86a057107c8058dd28733372c1d68398a017106c6e68f1b16e30a3c6ec40b985d20cf480592e31bb61dfc7d68f4b0e6249045b88145028e36fc6e080030172074c0ea808b00ee372c6eb8ffd1b0e0c143aa8dd2939f278c6ed810500d60ffc1818621051e469c1368271233605bc6e380290646370c16d8dd502c60aec6de82830a42273c2a08f392239278e4f181631b7a37248058dc5051e408e0b78dd5020a280c20d8dcca0170bb424d8e6b0c1e0cf412c877f0f063d2c3e1928902891f0613b8c8b0c1e1f047ce925093c7377c29089e2859f0414035904101ce36f40ef82ce9ffb108420f8d8713c705bc6ea47b1857609dc189478b8c9e0a8c3c587b113c53fd692e807c9fd33cf46e74fdf9f6636fa7bbc085251d3d060e181cb038e375c6de84a30bb614b42e14ea79d1e0ce46e58ea71e2302140418dc706f236fa753c813049e1cc400292ca9d2702140438dc71ba2127c8be4e8f84b23d1c7d68001264139de82b8dd89cd709dc13f8dd91b86361c70790571ba5383e13e8dd90842361c17b860f083e3f346ea810502ce37046de83b7067a24cc7aa8258981711ac605469d83d6128c035810722fa0c1479c808f1bb21ac484784d50ce21a726fcc493091a37446e9808f0ea9379e2358dcc9bbf058c6de437585d2019c127874b1f2e086410f88070572371c34083790c9a0dd44fc41cf83ae073c6eb857b1b7d36d630f8dd89b4f24146de4d93a05636f2663c1ed038e07146de8dbf25764432124c28b04911006041817d03ce01b46498d8702ce058c6ea8dc1083e106c0e28dd31b9a376408390571e36128c8be8dc304ea0a3c6e48dc70576371417480f9125a3f4c20087969927079c0398423083a10846ea8dcd1ba6059429684a30bb624ec2de801b005e046c1fb846b21b924c6246849b1ba6376c79c9235099a431a41bc2f90922103c208851b0a7214c43068dd71baa075c3428931100a20da645c60f078e126c2024c5f8a3614e43c98dd709b212740eb90228c2f187430b4c5d813e07024a0c9411b4e) (ReplayFast.packedGroup 6 0x361a32bc2e7057624b2312cb7101b50e5606d8dd9051a37246e182f381ea48820a3c0db028e0b6e1468dd8828f370c0a38dc8850f373478f8dce828f051c6c3803b066e01d40e180f500ee1cc43d58751050e05546e5428783ce078c7ef8dbc82ab0eb41758394828f036c132833703860414145814f1b82370c6de82f31bb605d40aa87591f66051c6df851b03c636846e581f31b9d05566e483370f5e0e9c86a8dca822310546e740db8222036c6c3814f050d036e06d811103b6370407981e71b9601d407080770e721c9c0aa826b23da08846e38dc3209e37220aac14f0221036e08880e101b60354643803b007a370c6e6822104da09ac383834502aa45da088c1111bb20a1c3128ddb1b7a0b6c070908f0c4e09b2312d137019e007403e81119b7a361c088909f1b7904466e081dd1b96077c6eb81d91b7e189489b8ddb093a0be408846259b8207740ec822b04520e12185c0e3019e4af403e4287819e03847fa4075819e038413a82871b7a01d4185827102ce37546ec8a030c4e4a5a185c287029e36f2143c27506160a1c03a430b84ea0384135801d019e01f403a4287850e09d46ec86210c4e376c16dcdcf0936033c5018dcd066e10646e990571b86195c16d8dca850f09d406780e122d501d60708d871bb201d48cd89d880eb37646c380630386038430686210c4e18946ed8dcf093601d46de81e703c2076c6e58dbf1b820be404180f3083a1d143a58dcd1fc6201c342828704d647b410c8dc711160c2c6e4428781b603546438269050e0d140aa91771b8501d66ec86211bb6189c6e7849b1b0e495c03a8dd703be408a92bcd8701c209ac11089d880eb373c2918ddb0c1a070c19b81470eb61f0c2028075001a0044391924185da372289bc0e124d609b2811d09f1b810bce13a902303ba0bcc6e0502396e2408a447c7310ea2223a811cd871b960be484f8dc103b2077c6df8dd7093a04460888a0181ea3722179c1e31b7e020c5b88d8705e6408c5009136a04707ac6eb849d03c636fc04191790386038c0708d8701e60bcc72990231b9d48fe0418722a3bf12046f68085001a371c202860d234d44de1108dc2a13f07b4819c13f02e10446088808303860cec39142f381c6033c06d82f305f2371c6e5921b03ce05c2811c08321921d0c28d803d20fe3732127c24f1fe7204c0029320940307740f58dc11402375a7a6c07d1b0d377e3198a07895e105a4f1c2e71b9127661438dc2939f10846e74919876e40ca3aac28f19250dce0f98dcb020a37040e387551b8a24643bf8f4b028e3e7c28d852306e645e248cd23525c51d565b886578602041c0828dc1038e195c78d807d0eaa373400e8dd7078e09b4291860d1e9a051a0f9c9191ba607cc1418dc8872f10646e641f3820a37040e3848d01f60cec1d781f3139e1d643d78396939f04146e081c700d23e7c00480c905d637220f9c1051b8203ec0e38c8519123d2c3b987a91f6607cc1b7838f23bd09e619d821b04f20bd4129877f1fd63d2c7ec89cd80123e7a48cc33b020a37040e382db1b8a086c13c82f504a624643bf8dbf1e96051c28d852306e7375c0f285db1d2d0b6e0828dc1075e0e4c0e38dd9051e37241dd82eb1b920a0c4ec888d046a01a44a68a07047a0b6c7de91a7093618846ed42cf867636f205cc521017109062ef85c2820b37640828dcf0482372c1678dc8820b04141b98dc5051e324c00f807c86e704147e68dc3139e09d46ef8dcb21ce1dfc3d48f4b1b920eb419c81631b7a27346ea8dcb03a60dcc2ab8146939f377c6e5810502de280c03e8dd51b9a058c00f8dbd25a2074c6ed84251ba638bc78942cf939e371416790228483278c6ed8ff31b8a372412084a5226e374a83dd2e31b853fce0828ff316e201f27f9cb71003a0c041368dd90c4e18846e789e31bb53f3e83d81469bbf377c1204f55a28a37424e6c1d305d60eb40b78d8701ea0a2484f8fce906f0ae418842cf820a3f346e1827521ce1dfc7a5877b1fc6372419c82f50436278c6ed88371b8e023417f89cd01c607640ed82cf248236fa4e6c2ff011a04140358ff31ba644dc0734837820a3f349758dc2848304147e68dc304360944035921b1b8e0bbc12082751b9220dc15d82530ef63f8c150424180d6041490d8dc705de3f346e1821b02de280c03e81631baa373400f80351b7a0cf413c8dc905b6094c15d877b252e1ddc2078241224e0fa44e64ddf9bbe3714147862722d9377e25384a1095a1224035810503ba29fc6ed8dc905ee04147e68dd1010e375c6e9827d01fa370c10d825102c620dc6de82531f3a48fa53fc30525a212bc01580e6906f371419e8dde84b7376c352849101fa183417280e50a3620dc6de806503a605246e282fb1b8e29fc8ce414983a6019419f800b1fb23f9c7f5800f04b5002e004800b02911ec635280fd05ca0c0417e8dc51b8e383c7358dc31fa63d543d84837881620da841c085043e4a1492b8dc304ea09fc8418d86a30f376c07280d10922126c24e84971ba6373c6eb8dd1081614ac6ea92590bee25248c385ad09b1496629592591eb249e42d68a04a64b10ac6c353198d461a9426c8dd2a62f071c0e493139b7a0d1c6e55307883e37526c8c34702b604646c853038842374a980c2e725d70aec15052e98842361a850c51b0a464282960cdc1255f)) (q (ReplayFast.packedGroup 6 0x14a66eb8dd1084214a2342c9e31b8d0d9e01382e500421d44017801b190e32fc1b386a10c6318ac3184367805e1d44172810d00ea046c27a811f09e236f422c8dbf1ba21a8430686331b9e0d9c2e28dd68cbb498427a85c48a5344e46c3422d895619748c9422b8d0a321c115822d0a523754018801d0822034c2158d87051e01f2342c03108251a06032806722fe36f232bcdc11b7a0594299c42b1ba912d66e2821b1b9e493c3c18feb1f3a1f0c25a91051b8a373c10d924f0efe3d2c7f5849b05ee019c0828dc1028e374c07b85331baa059c8c08dbd1fb20cf44e64533883e373a25ac49b05ee183c03381051b82101400684b51bae051c6e980f7083e1d2c8c08dd4896b04146e081cb1fb207ce07c8dc883cf372430681e703e60c2e1418dc283e73f34068919b04fa37120f3d1690d4604146e091810c1a123407b806903ce370c7e680d102ce466c1db8dbd1b8a0c5c19e879b0f2e3fac34041e7a2d21a8c30681051b8209246e8848d01ee01a403581e703e6371c1858ddb0c1e371414791a68617198492341e78952023c24680f700d201d407381e71b8a183c6ed8f3905fe372c6e383b123fd079e03a913f0606371c6ed8085057646820a3c0fb1b9e04146e084a3020e051c6ea91810bb613646ec90571b86372414181051b82372407c86b11bb60bb424d90571b861a8c083806900d601d40f38dc5227e371c0f9c08505763e5a0f3cdc90d62376c17690571b86041c0f341479bb2372482b8dc3020e128c07d8dcf020a370407c9169028e3c6c13a828f1b8a0edc0f38ddb0d3a1ac46e584d90392439c2e392150efd079e0828dc1076e086c07c806b00ea493c3bf8feb0ee61e6c32b83171b8e4c648be85c71b9607240fb4147a52e03ee0828dc100d601d425680fb005e0f341ea8dd91b9207840a381751baa0edc29c8e2502b507866e483d51ba2021c1e68dcd1ba6122c7519169020a370407c91612302187c3138ddb1b8a1a940338813076e09f47e34147895a14ac2ed910b0b7a3c7433a858d090903ee72b80fb028342346e240fb895a103c29c8dbd0a66146c72b860d190e05046e980fb01ee376430f8eef1bb60bdc86481491b7e0ddc6e540fb8282374c24880fa828312b42078539018203ee6ed92d11bb103060828dc11b7a071c7174075838601d46e281411ba603dc1858d87020a37040608dd703d207ac0f28dbd1b9636fc8bc82f5067e020c39184b5028d03060a08dd30616361c0828dc10b9a123c07b80751b8a019c0e180c11b7a079c0f08dcb1b7e0bd404180c90ee603ea060c1411ba6123c1858d87020a370407b81f31b9e01d46e280e30d0a078c6e582f5067e03043068415228a146c6e880871bd91a1603a8dc5246a36fc04191790282374c24780f700ea37140e1833d0e450c2e0a08dd301ee07cc6e780751b8a038c21584271baa37346ec85bf20fe21e4306861f0a3614c46eb8ddb1b7a189417b81492192372c0f18dbe828f0ebc80240fb875e07da060c0751b8a05046e980f70182070c17a81f31b9e0cfc0a48f470a3609d418540c18282374c07b81f31b9e01d46e280e3010e020c0608dd11b7e0f540f081e31b7a372c0a4851b081d03de07b80fb028d07ce0a08dd303e64ba2140c60d0d3d07ce0f98dbd02ce05049838dd283e705046e9848d00ea37140e186851b8203ec0f985231bae07ac0f28dcb1b7e45e417a833f247d07ce0a08dd30d0a370407d848d03e6372c0f18dbf0f9243220f9c1411ba610846c382811baa033c6ec8fcd03e6370a342c1411ba6123403a8dc5020a07640ef81dd1b0e36fc6eb8dcb01ee148c4314281a05e05066ec82811b0e04146e080751b8a372417480f900ea37140a08dd70c4a24b404180091b7e07840f18dbd1b961a1419f89d8828305040f48dbc828307946df81eb1b9601d46e2833f028227663ab89d88c4b12643128dce93b301d46e282811b0e415c83d492d8502361c82b8dc300ea371403381c301921d2c7a58f9d13b224b46de49d980ea37140f38dcb06724b8a496c2811b0e415c6e180751b8a019c0e1868522f2078c13c8dca8d0b01d46e281c321490a0603a8dc50502372c0f381e31b7a36fc3428f4b20e11a166ec82811b9607ac6eb81e303ba370407986851b9e18946df808300ea371403381c30f920322312c49d092a376c3128dd08f9301d43a8d2351b891a161408dcb03c636fc04181eb1bae079c6de80751b8a070c24c852317063722140c2811b9118961ea92d085030a046de81db1b8203cc0f08dbf010607a46eb8dd900ea37140e180e3019e09fc1d8862503ee171c26c80751b8a0bd403381c30d461ac44348ddb157e1e5a312c2811b7a076c6e080f303c236fc04181e91bae01d46e282f500ce070c3b787731026439424c860d0c4a373a140c0751b8a0a0403a8dc50386280431f4625892a3d5203acdc900ea0e5607c80f5028f37040828d8680eb01d41db83ad1b8207746e5407580ea1e6c39a839481b700c42084075828e036c03a86250d0a373c16d8dc3053a189c77a8dc705ce4072342c6250d0a1d4406d8075125a372c175830f05b60ae417586850f921eac0a380db038603846e1829d02aa0aec19d8dc71b7a08a477a82b703d21834310864d1bae46fc6ed492d8386079c0f181eb1b7a45e49538dd68d0b1cc41cac3950c4a) (q (ReplayFast.packedGroup 6 0x375a0a0cdc902fa0c2405d8dbd039a020c0058dcf00ca02e49358ddb02822dc424d828d1b0e204c6e1873124410b3e1678309872a3722167cdcb1bb218846ed8119054b002c6e7849b045b02ec6de8083039a074608680b90e4505360e6808300ca02e408680c91e9604647cf41419ede1b8431b86e30241002e00580bb1b7a050408d414585fa37246e3839504fe3dda0a0d08d005e10440058337017636f401680e504e6046e19e8dc48017002c2568dd7017636f424481d50942374c07b810d0172129c6e880870e45002e05d8dbd017200bc00d8075081e104428d860d0016374c08d8d87020a1f240838dc100fa071c13a82631f9e371208dcdc9072a00bc208860d081e02e408d8f4b24da0502005c02f081e002c6eb852b1baa03ec99240c79bae14ac299400b81ee00bc208860d081e13c428d80bb1b7a02e40868c8703aa123c7f38083001636fc6e2811d018d046e05d8dbd021a146c0a2411981760b3a08bc4ad094e375c2b68dd081e71d8c3d787890ebe3fac10f833f1116094c1849058817702e4086802f190e045c08c811b1b7e020c05d81d101e6376c1818dc91b8a0e540338373029a373c3168dd7045a374445284951f55053605d80f31bb637241818dc504fa0c146e582ff1b8e427405d80f31bb60c0c6e28067022e36fc17f8dc7043e37241ca81d101ca020c05c810d005e1dec7f58fe30eba3f641528183092619340a6437381e6376c08d8119190e18c2079c0f31b9105362b584591ba103ce08b80bb01e6371418082fb02320e12079c0bb01a2006c079827504fe3d32079c39503a202ec07281171b7e020c05c802f01e6375c24e814d1b0e0d2c6e79085072a3ddc6e382fd259e372a1a5c3950c1e4a146e18e0f1cee374a0a6c1d100ce045c6df808301721d2c7ce814d1b9e3fcc927414d81760394017814d081d03ce01780f30922126c6e986631b9d03ce033839503a202ec08b8dbf0106046c08c80b9005e1d2c7ce80f31b96074408b8dbf010602ec072802f20da373c30792ce81e7039417e8dc7043e493c0798dce83a302ec07281171b7e046c08c802f03a207146eb8dc1020a361c079925d1b9d03ce64385391bb2186420b40bb822e36fc01780f30802373c05d81d120da375a05dc027004201d407980e706e637048c2834b1bb6372435284910a5203a43158dcb0176371408b8dbf010618d41ba43738696376c1b986228cc714e478946358802373c079802f2109188e08b8dbf038a03cc2008dcf005e421405d8dc500ce045c6df80830172009c010807501e6039c07480c90ec210046e786351ba214a408d8119021a00bc6438f771b8e060c2b584590cc61ba429e8dd90c46105a200c6351ba20d2c6ed8529004e008403a80f301ce03a43158dcb0176371403381171b7e020c08d80b9005e183c24d92af1b8207143a58401100e114c32686868c6b0d2c6ed8497004e008403a80f301ce03a405d8dc500ce045c6df8083023202e4086869d1b9e1a147ad86351bad1a161a58ddb092e10c4013802100ea03cc07380e90176371408b8dbf023602e408686850f76375a34ec34b1bb602ec6e2860f0d390d2e08b811b0232321c3a8834b13121ba2314c77b1fc60a921a5c0f30c521a7c3518075022e04643158dcb0ea2218c6e88529004e008407380e91b7e02e4086834b07060ea41d58dc9062e1e643ae88a51bae14ec32e4629990e045c08c811b0ea2218c6e8860d0c521a746e748638cc20e0a3a8c0f30c56372c08d8119190e18c472d469d8a52009c010807501e6039c074862b1b9602ec6e281171b7e02e408684930d0a375c20081c52581100603380831e8e1d2c19b8f9d08011a1603380830c6b07440648761114914a605d8dc503e709f46e4414b8a52374a079c14b01ee374c2508dcf03e6361c079925d1b8107ce08281f31b81052e08b8dbf029607440e28dd71b8212b4251902b1b9d052e0a584a7093e373c6e98421083e431c6c3414b822e36fc04180b9091202ec6e2806701921d843a58f9d0c56372c0868dd1114a375c2568dcf02961002318c6171bb1114e22c84530b1a1602116ca07045a2fa2316c539140d18ae08b839302320dfa1b9c119022e00bc24e84910936375c6e98dcf1eb63c4a05dc14b01750d9e5b892e88177046c08c802d190e09cc05d8dcf018f18b431a86e88177046c08c802d04e609ac08b8dbf017202ec5b88d871402031c0e88dd709464c0a063cc870c622dc46c38ddb093601a413a8083018d02ee016826b01762dc46c340bb804e008403a80e701d2321c08d8119005a09cc3188ddb093601a41358275022e36fc04180b90176031e7ca803b1bb20a346e140bb804e008403a80e7038a3704210918481730b949208ddb005a1d4405c926b04e502e69208ddb0d3a373c1b38751021a01d46438337064a02e4306862b0d2618c46c5811b09ea36f42e28dd7124e3744330868481730c9419b92411bb61a746e783670c9a1d4406380bb05ca00bc00d8021004e00b4643826d04ea372417382eb1b8e372c32f8661068e0d243748dd11b7a3be408f83cb1b7e218c6c3828b1b86251405c87531baa1f2c1b983f9086e46246e948639fa200ec6e1919b1bb11f260108027020e3e8234ec751005e49046ed86331cb90d9e1b392411bb50d9e1b384a5095e12c42558dd31b9e) (ReplayFast.packedGroup 6 0xc1417f83031b96371c6e28339075a09f481a811d9fd61e6c18782bb1b86415c08ccd870852108c6e68dcf01930f3496840bd8d62129426c8dc90bb6178c6eb8dc10c4a072c1db80bd1b8a0324086c60d0c8903ce6d38d86817b37241ca807500de0c0c310922f227e0a3434d8275017903261ca807500ce0ba413e90831d4e371c6c3808d05fe01ac07340bb89aa164c26c40b98ce60b8a010c00b00520064015808f1ba237642498dcf0c3e492a005c075004e008401780bb1b7a002c6e780c91b7e02e4244849b0932124c2468ddb1bae37446e9857b08a23c6443f8dc1041a0c0c1828dc51b92372c0a3929d1b0d02e605d8dbd01720434010802700ea03cc6eb811f028a04646ed81210962039c08e91851b824aa46e4411d828a03cc6eb81191bb6048408e811f017636f405c810d029a37040e38fba823304646e4414d80163ff46e741198016373c08c8dc50c1e03cc6eb8145023a047c05d8dbd017200840138e6b0026071c0a68dc0828b047c08c8dc50016373c05d8dbd0172051418481b71bb6183c0a48dcb05fa37246e38e6b0f623f4c6e987830f86465c6458dd11e2a37320dbc11f0232371405d8dbd0172043418282ff1b96371c0e9833f206d051608f81191b8a03cc6eb80c91b7e02ec6de80b9021a15ec6e88087061205146ed83051b96074c8134145861203246df80f31bae15ec6e8856b023e04646e2800b1b9e02ec6de80b90c1e052421d8dcb0c9e0bf46e3411f8612002c6e780bb1b7a14846ea851b01e6375c0108027023e071c6e08145029b4364815414581ca227a08fc0bb1b7a04646e2833d0a36047c05d8dbd0172043439180f31bae03246df8021004e01d40438dd1095215ec4be80e6823f03cc6eb80c91b7e01d4072811f010e37442bd85c4823f02ec0e88dbc823303cc6eb811f05f6371c1818ddb010a02e46e48395017636f403283011b96074c3a687d1028a204c3b780e5021a01d408c8dc107623eec0e9851b207216f20a2c0c91b7e002c6e7856b0af6219c6e84119823e0bec6e38085017237241ca80bb1b7a01941808dcb03a61d343e883031bb603940798dd7019236fc0058dcf0232146c2908dd50bba05347998dd10ad6219a08cc11f1b920e5405d8dbd0602372c0e982fb1b8e021408c411f828a361c0648dbf023e00bc00d8021004e00b46438b7104d609b4718861b1bb105160058dcf084205120a6c4a9263d05160798dd7023a03246df800b1b9e02ec6de8065017204340178021004e00b403a8dd321b2128c6e080e7038e041c6c381450a3614846ea85db0b7a15ac2bd8dd1010e0f2c3a287430f9600f401d84351b9a370c22d81b6828b03cc6eb80c91b7e002c6e780bb1b7a02e40868fbb010e10746e88dcd0af63c5208ec021004e01d407480f701ce128c6e940f3861203246df80f306f2371c04280bb1b7a07540058dcf0a46046605c810d1f7503ce1848dcb0016373c08680bb1b7a0464831875b0f863efc0798dc503aa148c0648dbf023a019405c802d1fce0bc40068dc7080a0bec3068273225224aa079c0f31b9104860648dbf005e02140438dc702423742079c0bb1b7a07540058dcf0a4602e4086839501e6361c0828dc11f7602140a28dc68297183c7358012828b03246df800b1b9e02ec6de810d06f2372c19f906302831eb486a40f3872a03ca090c4ab0cc2064422c40f3817636f405c81d50f01004e8718013080903260058dcf017636f405c80831b920e540648dd70932394a064c1451b96009c010814b029a05046ed80c9017605f47b7800b1b9e00bc00d80f3092612346e88dd3126218f43588d89045903ce0138dc901e6008403a83950296039c05d8dbd039a020c0be806501720434017801b0e8a1d7465f8183024215ac16741459b9203246e280bb1b7a0cfc0a2414b8282376c0058dcf095612c4252814a829b02ec6de80c91b8a0cf40a6422d997e0e0a0a6cdc901e603246e2800b1b9e02ec6de8021004e01d40a28dcb029a12242468df901ce46146c388451b8105366e481451b960e540a08ddb0192371405d8dbd039a020c0be800b1b9e019405c810d0042009c03a874b1fce3e7428d85230a42375c6ea84b11e72420492391eb0cde227c32e8dd30216371c35e81e724710516079839501923714116800b1b9e02ec6de8021004e01d4244848d01ce374c08391851b0e4a746e040f3872a05046ed80c91b8a02ec0be8f6f1b7a07340058dcf0172043403a80e5060a0bfc6e58dc7067e03cc1168183093212342b58dd71ba617147f884f11fd905060648dc5017636f40e680830016373c05c860f093605046e4839506960a946c3833f028a372a0a0c00b1b9e03246e2860f017636f40a6833d0281053605d8dbd0192371419e82a48283002c6e780bb1b7a0434010802700ea03a407b80e71ba6128c24f8dd7124e3742064c30902fa05041b980bb1b7a0324180814d1b95032604180bb1b7a073405c806502fa05041b980c91e96002c6e7810d005a01d4139826d066e0c941b38fe720c604846e9851b0a42375c27a8dd50946176c2de43738016373c05d8021004e00b403a8489093612646ed8dd7060609cc0738325024213d4167c4f112f905060be800b1b9e02ec0108027005a01d41678301061205041358337064a048427a84f1045a122424c80e712fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446c38dd922860d0a082cdd901ee0bec6e380850602372c1818ddb05ca37240088d87190e04146e78627200242c48a283d91ba2125c3278143051a4bbc19b86ff068a36f40e9871e8287371c1ca80111b0e370c14283ad0f09041607b82fb1b8e02141808dcb0606376c1728dc9072a00446c38063093606dc0828dd118160f3c2358f150c9a0fdc0e7805d0e96370c3c482a2820b03dc1808dcb05f6371c1818ddb1b920e54327810504ea0a341d69208820b03dc17d8dc70606376c32781b709360c046e580e51b920e5408281451b8648243c583b10d46050a0a2c221028906de00881b71b0d07160a389491815051602e824a820b00441448d8681ef01bc6e480111b0e01d407b8dd31f8a37440a28dcf051204120a2c0f71ba601bc03a84a101ce00ac6ec86272161041607b8dd300de372403a8431020a375c251913f01ce371c05e8ddb0c9e051425180111b0e16ac26c4145817a37646e383950d461acc3c386691b860a34448410581ee374c6e480111b0e108c6ec80bd1baa376c08282ed0796124c04383950022361c031800b00ea3f643a587bd0f5e051442e84051b7a42841a383370731051617683950022361c03190e10e6218348cd92211b8503de6ec814501ed01ae173806a828b37241ca80111b0e018c31392490242370c6eb803b050a123c0e28ddb04560bb41398145228a37440438f94838b189c03a84af01f506de20e8dcc828f11ac26a41439b8200446c3842309b2178c6ea4105839607546e081651b7903ee03880e70056104207bcdcf0183004497440839b22372a035c2bb0625019e03e916d16ad00466ec81051b82019c6de8065038e01ac6e980f7002209d414782911b9237146e19169076e0cf4971877f1fd63e747a587730f363e7c1408317001212dc3a5401180d6374c07b81051b82019c6de81c700ca37248b480c11bb600446e7861f25a245140f08dd11bae3b242e6911e802303046ed806b1ba604146e082491ba212ac0338dbd001601d4008851b0a46375c07d80831b7e21bc2bd90cf0b7903ee6e4916900ce36f403281051b82071c0358dd301ee1234409876f0022148c6eb851b0182376c1248dd1095601d488685c70b8500460828dc100ce36f40358dd301ee37248b4848d038e120407d92a91bda106400883371b9a1014501860d01a209c408d40fb9b9245a40338dbd00d6374c24681051b82071c07b8481083e37540608ddb049237442558085001200346e38143080a0bfc3308fbf0c1a1a6c3b881e71232375a060cdc900d6374c0608dcf260e373c0358dd303a2371473581b6818301ac6e984911b9245a407b81051b82019c6de81c700ca0edc07d8dd70b9a0a043ba876f0e4e204c4998085001209f46e390051b8a0cdc8f6406b9b9202f46ed80671b7a04146e08107028e375c24e90571b86071c032806b00ea0e548b481c501820a3c6e2833d25c609e47f58dcb1d263f62060c0bd1bb6019c083807d003e3c4c64980c0838b45a41ca80bd1bb6019c6de81051b82051c6eb849d038e373c1168523003a01442408dcd19160f1c6e28405051e18348ef833704dd019e86380671ba602f46ed8219028e375c24e81c50a3604146e085cb1b920a043b788030b510a061ca910c845b02f46ed90571b86041c03e8275051e12d20e2c1051b82072c0a38dd680cf08640828dc1190e019c0e581c9038a375c6e58dbf0a7214ec6e782491ba212a4663857b08a20ddc91d421982ce375410c822d205e373a116c2191b9e059c6ea9057017a370c6ed8dc90506402c25a4219801601d40ad81671baa04146e0806b01f6375c0e580671ba6128471283b71b91019e6e4821922d204146e080f70966002c03a822d1b9e0edc0b380fb03ee375c2f5876f091e019c79e815b1ba23b2434083bb11dd019e0828dc1190e0edc0fb876f22d2054c29e85350502204c03388ef1b8a0eec1478f8a8503021404188f11b8e1f746df422d883e431a10cc1051b82173c86341d1820a37041248dd107fe37241cb806b001601447018221061606de6e781051b8207446e28e0f0c1e370c9288feb0f3606da0e8c1051b820bb4246806901ee2dc40e8872702ce36f40e383b70e960f0c44641d1820a37040dbc3b7126505360e58dc0828b07540eb931282434584299411f84324c046e3411d9b7a074c6c94119884610a414340c181823712086c1090d62129482440bd9b92376435884a5096601d405e80cb019a03448c281071b82361c08c8dc5023a047c6de81211b8e04340a281cb1bae14b48f54145866e0ba414483b7072a19f46428c89028a373401e92cb201a1cdc39c87a90e4e0dbc18b838f23a105161748395066e405c6e182230512002c02e8e03006637441e68dcf09260a04747410d9b9237046c38dc5023e36f4174828900c60e54005810c824337242598dd9017a46146e081071b0e129435881191b8a047c6de82e90512018c1ca800b02420cdc086c93b1bae18940e5810d1d4d04866e482e905120edc1ca867d09663214644903510da3fac3cd830f057a474208fc33d1089047605e84b3230a1df208cc0d1023902f66e486b1094a01d405e8dd5023e3964073808d1b8e04646e2811d8c421a7a08cc27d1baa047c35884a5024204741db8dc1020a0462090c2811fa5047613e82e9072a047208fc39505ca) (ReplayFast.packedGroup 6 0x74c0088d8700c6001c0748f95001e372c0068dbd010a00040048dc70026370c1118075111e01c203ac00701a200446c3827504fe09ac6e24071800e03a400880771b0d004e6e580111b0e00240068dbd03a6001c074833b00e9003e6e5800f1b8a004c0388dcd001602146e38229010e374400380cd229a370c0048337001a36f40e980e90022361c6e480759f3e3e8c91040719b92004c0048337001a36f40e9800700e246146e081411f3d01c600884271b0d004e0068dbd03a600446c383370e3e3722007c00d04a20d3a006c00f0026373c2988dd51b9200346e282e90022361c13f800701d210ac6e9807102321dcc30690e480e3003c0098dcf0a72375c2988dd51b92001c0848dc10396172c14040138022361c6e4800d1b8a003c28d80131bae14b4926401385d200446c3827f000e126400981cb2581004e00380e90022361c0418012801b003c00380111b0e00346e785311baa10ac038400d801e054c6e4800701d203440088d87001a1cc49108dc3044201b616d826a801b003c0a98dc90a3601b46eb800d05da0b9c6ed92891b8d00360088dc91fde001c068800d0c1a1a648cd8ef504e6047c6e1400d89321ee400380e90022361c0318405084200348c2814d102501b6003801100164abc49d400f800e03a406580111b0e002c03a815b001e373c6e4806d1b8a0d1c1a683451b960a2418a87310f56169c19b800701a601d40aa93171b8208442e1406d801e373c0088d8700da020e0a2930280db372417480111b0e09fc0078dcf001601d40ad806d066e001c07482591d1e10847d680bf1bb246143988db51b81003e0038011001e0594085800b00ea056c00380e901a600446c38c871f523724789929f246a0bac2fc870701063712007c0070022003c038d18502f500862aa855b16d9003e6ea80112649001e0088d87000e373c05e8dd3001e00842568dd70396075432b4021804202f46e980071b9e00449068d868043003c05e8dd3000e373c0088d87004236f40ea80c6804302f46e980071b9e00446c385310a65003e05e8dd30022361c1a180c11b8e023405e8dd30042001c6e780711b9203dc6e282e90022361c1ca806300ea0f340078fd9010e3744253917d01ce372c17f80f304b63cf2079c0071b9e021c6e884a70b7d003e0608dc7011a02f46e980071b9e01c46e48075001e10448be80e7081e372c17f825a801f3fac0088d8700c637241ca802101ee371417480071b9e129c6e880870e8a1d7413f84ad1bae3b243cb80bd1ba612bc6ed86a5062e0eac07280c11b8e01d40798dcb07520cdc1bc82531b7e003c08b818281e7372407b8dc505d20e540088d8700c6001c6e784a71ba212b46eb8ec90f2e02f46e984af1bb61a9449c40c1817a374c01080071b9e372407b8dc505d200446c3827f072a018c7bb919d0c1a201c2138dcd079a451472e8dd11bb6193c3528682817b02f40038dcf0022361c6e480f71b8a09fc1ca811b0c1a3c7c6e6803d01823f2c3e640c1800e373c250811b0c1a10441e2929f018237446ed807500e20414079917d1b8e193c6ec8021190e10dc22d84d520d61acc08e8dd703963c846e0411d8a72177c93b411b818237446ed80071b9e128403a8071020a03cc8be8dc70c9e03dc6e2821f1b920ba40088d8704fe18a47e941058182374404381051b9203dc6e282e9072a03046e880870022361c0318021000e373c13f860d1e3e373401e8f94820b00846e480f71b8a0ba40088d8704fe0e54031824e81e7372c250807503a6075c0e48dbd1bae370429c82408183001c6e791450c1a03dc03a80071b9e01c47e28dc91bb603041838dcb07aa023c25080211b8a0ba41ca800b190e3cf47a7851b029236f429a91a3006600d46ec80c11b96001c6e78f3d004237241ca80f71b8a0ba428d81491b7a14e46eb81d707aa12840088d8704fe018c7ca90e51126201462f40c1800e373c1ea84a1004201c40088d871b9203dc6e2839500ea45f46e38f13228a18340e290831b9a10a46ea853125fa36f40ea8dd68043001c6e780c11ba600840828ddb092e3d52060c0f31bae372407b8dc505d20e540088d8704fe030408e8dcb000e373c03884910916376c6e8808f1e71041603a80071b9e01c40108ddb092e37447e284891b9203dc6e282e9072a00446c3827f018204746e5917d230e3cf2010c0f31bae372407b8dc505d20e540088d8704fe030408e8dcb000e373c03880211e7103ce6e480f71b8a0ba41ca80111b0e09fc060811d1b96001c6e7807100ea123c24e84951ba6376c6e883051f8903060038dcf001601d4036815b0a72375c247849d0286374a003c00b00ea001c06280f3020a146c036815a800f00446c3800b00ea108c6ea814b000e0cdc0608dbd02b614b40b2814d1bad030600380f70235001e07b8dc50182374c0a280111b0e372413f82e904b23eb439887830f86052c1ca84231baa01dc0038f41080a370428d81651b7a07546eb84a3113d052e07b8dc50182374c0a28dc905d200446c3827f072a002c03a80f3020a146c0ad83371d1d05163078142820b051424984991ba204146eb41458182374c6e480f71b8a0ba41ca814b028702f46ed41058182374c25180111b0e10742d58de709a503ce6e480f71b8a004407940f78022361c0828dd3139e04146e980f701ca)) (q (ReplayFast.packedGroup 6 0x46418085288e43017480d471f8486091401940eb81d6474a381c4e522a11bfe4cf836913051b8626486bc8d672a3c3a0469d96063284620469b82fa446234cc55f152d1a1e38d86648a4b1bec27185a10e1a261429246858e062d7207bc5a1097203da24cc133027200ca21dc10908750bc61788498832f16640cb46838dea22f2340c6f918b5198e337916e8cbb124c93843e38b2e0f8a094c5890251195e33a90b88ca3158c96d406f80de44fa31fc58b220518f633792c28c6b139496b46318206426a316c4ed124518ae33b82e28c530bdc7eb42c18e1e0b02312c58d1c89188e1918ac08c3719d472843d7879a0f5c28b46199e7a4b4c24145d38cca19ac257889a8b9b091c125822301fd16f654a873a8b57040495941cd839a498a2d4c5930bd9169e03281d30e95016602c824c8adf015c1e7847107ed051e24f81468a7b03bc946453583c645f2299c57b1e7514a636f92e6822304444a08423083e106c6d24111822214a421484251b5914a675d842b1b4504460888ebc8a1b0fac2ad92fa89df1bb44328f8310321b0c90e44bb902e1bb490e86c70e5512de2e8856f096610c45da44b589be43da24cc8cd0029121e33c837b224632fa152c677054a0b8a0cdd0090336174a240cf830e1a1b1c91644738de246c2232c13702f511662b39152889b10641ea443b894a00420fac6ef03e910462098ed483eb17c40fa440ba18a1812202c39110c910062c8901887b3164c5cf43d58be21842088c1111d9d0ea66f584d50bc90c5618a8ef506f90e6602e88e904990e5e1f983f900ae3cda1cacbb1141627a41b68ab0870b21dc1c28b2706d22d6a1c2c35b06be2eba1bacb2b23590dce6268c530cfe31421b3c08100c61e721a9c7050a890d2e5bd812b13390d26491844d01ce061e2dc8186868f19ac332834585fe1a7a1a1c5970a210d062f18fa4867f0ad41194315860209ca185c21f0e410c26025817085e319c478742db87360c8488e42cf89da445a15ec0750dc646e2152c247049619dc80742a38c5e41e2143c5530b423e02141c6f111750a0685d840e84fb03d496583b7261109e614290c284e3018c13f82e91f2909be6c6886484d7109c6dd425b8b6617ac250854084a7155c20184731f09093e81d8e5b06f9068633b89a8822b04540c9405380a602ba0cbc1970342158c60b41a1832e165c5eb81a1032e162c2c8854b186e12e45138c24834331440cbc1970b1630842cb8bd30b2230c42a58563182612e47b1419784a606842cb858b1372093c2c8850d0a1624545df854b0ac616ec5de86fb0b42138c7b1870d10a2213c42c87fb0fe2204480485250ba6065c20c8e34849f16442c58597122a1bb42a58433097227445c8824f23ee3df2127c38f15e10686129858b137206842cb854b049e3e0c1c78aca849f1bec2b18bbc8343162c4dc825b097206841278c1a84b7164438d825b096612ec61a8c290be6487440a88270ca219f435c425b8b22096c23183e71851096e37687d9108e0e3c57e41a18b1626e42a584b90dda096c23281a10d8a1c347c18859034a37d20d0c1a11efa06644a141a1834a06842eb88091dfd096e37687d70fa61f6442987f9101e211c38685d703361b1477f42539386165c4d18591136e12e42c589b3086626f4127c3e70be648420a6c70504ca3e1c0a986e70db61b942a2840b029a38c2124ce07153109066658ade845b19c493a422b8bfe01d2114c4bd0d4d086633a8f0283e719dc12282e283cf2bac4f08a3523922bb20f0c4e509d23d4a0e8c66f258625242a3925a839f053c1908ea8838b19dc35e41b78d1a422a0c1c3f12571055636286c1235d053603c81450525052e277840b0a89051602c804f02ed050e33c82e2828316442f64121951229e425e8a66823f023c03783031725047604784a91d31046e2d08c1482331b7c3738352822f0bb47a441119282109c6d741058be2210207bc4330ffe4762079c66f24861992066c2ef1eed031e2b19120818b19fc35340c3864244541188df71cd903061c49090817f07ac2e140bd8ce60abc335408591460fbc041c0330bfe0ad403ac447214d01c60198ef907de4b12036c1030159004e33c8aee80230c148c8400f83464b92006c47f0cf23d642c684868017015c70140098d2e1a7c255866a800f110433890d2800b11c450c4001801a36f40089033000a001c8c280111b0e37244e7800105d6372c1738dc705da376c1748dc50186001c07480d3019600446c3800b190e18cc77e83410692434428d8315251e1cc2000c00d1b7a001c07480111b0e0004062800f00124612007c00d1b7a004481140099fd200246e780111b0e123c2488dd71bb618cc0904009801a36f40038011091a46148114005802200146c340018022361c000800585123722000c00f000200146e28f11001a36f400380e90022361c0318f95000600ec3918dc3066e0022002c0011e220014007c007001a36f40e38dc1230a07546eb80111b0e109c6e68ffd0856373c43c8dd4800b37240f9800d1b7a001c07480d30022361c0318fd91f2a2e0c7f580050a360954201860d022100066e4800f0022361c000828504fe01d46e182211b89000600380e90022361c0068dbd1b96074c000863f1b89000600780111b0e000401d8dc30013088400380d100d900060068dbd1b96) (q (ReplayFast.packedGroup 6 0x1c4414348858e12261235fc0631f2909c607a827082ab1afc0aa4349a37a2212144c4ed069109f6144827c84f300ec13c4bc78e1e442217ac0f91f25052617a8148810b4754042412d9b6e04b20fec55703f92d5607a9226953704248a548bd95362d521edc8bd07b60a5a575c6791fa914f6040853c939737cc1c68387139528e65758bc71471097e12f8c3081634c540584c31855608ca610cc2111dd265e2ad855115bd25ee4bd838f070e265a610c2ab184106d60da817096e302940f94b25831e250c2c186e71bed250e0c78584924f19dc5b891ba831b00bc00d8943124e0a9c0c680e695372a6c1af912495372c941b48a9a9843097c92a4b1f86d22c7a60ac6cd0c112d663878b5898172dc416e4a6182020b7a278c4f1181d28fe33c90be871329841c48387147d2986530838d15650c262cc8f75026e08140e08309037520ae37a882a97fb158c2728597111e12640634be98d9213ea2f0c5e107852efe4008638976b012c0e04bb180f60a725cfc0a3090513c608182de82af13c40ab4b9391de2df25bfc15f0a512a0e37c8a8289af3dc426b45b18b1216c25bec499203d16c62d885e896df133c26390aa8d7706dc35d43a7829e0e9c1a7402180422df42a88b6e82af1c240ab4b71a55a0b7a5abcdf1038a2cde21d83bc964f133426280e69637034c071821695df164437a8137040e159c3ff85ed250e30f40e04aeb870e28e2560c36915c12afe1b48b0c9563162438e418789da061a0a0c567042605024f0c8ef0dd1237646e89e0819f033c06985c0955b033c8214aa380ae070254cc6f50dd12a5e4ff8032952b15fc38c86e8951f053c1a74a7f85560b7251ac3a5074e039a513c7170d79282e2cb8a070a2614441f78498940f165c27488ef09320fc428c498d8bf62632500c5c303ca16124c6c6e30bf21264289470385ba263416f46358c6a1c0a4ffd2d50a2527be31a85610e070fdc38149e982ca17a231dc6390c7617e4839438b871639e23fbc1370fed274627389d093c707ac0734465840e11924ecd23117090c961928f7e93a31bd44b09060939f0e2c1c78aac939b1c3c61f404389922174009804310911b8633a86e0936f158438147818b5a1e024d9c4c90b51267e2278664837f166c0df499d8d261a54073498f85be3cfc4c6c0550495209e37791cc860f09841834815902a209c8ae482b89ca20aa4c4c0d11e4921862d088608fef365c03843d787ae1fda46ac1270c7d078637181e08eb71b8c373875a8f7b23543de47a991aa1ea23ddc8d50f751e2e46a878a8f1323543c4474391aa1d0a38fc8d50e3d126646a84988eeb23543ba45d391aa174a1a4c8d5069110ee46a843a8a6b235429a448791aa121a151c8d50545047646a811c90032354400482b91aa20aa0a6c8d50299261646a91aa836f23540db498391aa29fa005c8d5001525d646a917692d323548a6401191aa0042038c8d500e1256e46a8e30825b2354096494591aa256a4a1c8d51cc1250646a8b1a9273235475a493391aa25a2316c8d50c5924c646a8e02836323540d8420d91aa0832496c8d517f924ae46a8cbe924f23546f2492391aa486a490c8d522f9246646a918a922b235486f48f791aa4362478c8d51e71039e46a80e68067235401948ef91aa3be2475c62f1b391b161f586c50ae914361f5850d0d8b1b0c36288870c0915d64f28b36837f02ac14b81bf086215d245ec67901560b82041c3ef07e2020a45dc58b115f1bd48a348a591aa46e40c89117088e19bc1bc82a30cd23ce4266809d254106a615781a90179021646a808507e2228a03ac07506f246e203ac671088e01d433485f72101227e88b86e30b1a111c03a83790b0513d646a84f522b600ca041c8d507ee46e40c8808291371ba4317c8d50c5d224e2c6905291231c44785488f87de0d0a446c6c10d9243ea445c3e91c8521de13b8c6c90df451c00a486d8b1644b2433c67f1fed11462b5845090c70f84465485d8156050a422c5f1239521062b3915086730cec19c8e468f0b1e1474e478f8aa24992104c2090f1d204e11a8ddc901f1bbc82e480387ce200a404c28d17b9201e1f39194900b201445788eb1b6520166dc8ec7083a3b4a401c4b9012643a2184d16306111ffe2cc85188fbb05bc2f447d39c2a2bf23e6c6f5180635f22e7ce750b9e3b823e4cecb1daa106476f47c392fa17aa145c28b009e2dfa3decef90a2d1eee24c851489eb13d427980328f7327fc5b447b18bda077c2f247378e6e0d1a23dc47b21b512ae05e84ab1b391ebe3d78387071e26323d7caa3071625d23d6c07b0422042a3d5c4cf0d711d5633985ff055a199a136c2af2025019e14787550c4e00c403380d104d91ea604688f68f3b03d403182ed09363e523c5c3bd0786083c00847898bfa17fc24c4787802e18fa3c1c7831ce217247314785867a39223c1c5cb1cc508ee4f782390476290a3c0c4ed0a851dfe2a78c168efb2ba42a88ada8eeb32fc7fd477180724b2a3b7c3eb131e47c23b1c483257e11f23b0c54f1ec22484216475f8be248723aec2ad0bfe3c323adc2810c811b4e2a984e30b421b4a3a8c64323cd1d3609180c68e9712f435547458e523f247ee474389ca031c2b1865109320f342884741803249a20acc5b502b11cee017801f02791c8e38487228e6f1a5486947238a8a) (ReplayFast.packedGroup 6 0x3149558ac29b6b041c26a49fd9b6a27f244ac89506d623626dac36b06ca2a82224c02b089129fe1218dc6867f17fc19f48a5805229fa2bec58b0af9097e2fd825e82af00bc0ab489f8bfa36d2447c4e9111d2026404864a8f731c4485646d38e221b4a12fc32704bd01d64528075113d1bfe37f87b88f07167c3c144878116121a129c6fb04a5393e1f087bc9c932b0c1f58ad29c8f29ec534850d14dd316e045808f0b052a8e2b2930a825f157409747c3835e316c74087c292b74754273895a8f8706bc62d8595026e081c2b387ff15461f0c8674e458aba0f945b3475b81a645cc3ad4e43a1122b4a0dcc019126606e2551c135154538d68fd90550cfa441a504ca0906d62aba609c70f182538c60308e2f9f061c3c85b894685673bc41b482b29827155c6094e29893221b265fc591125d2fa612e833e84cf24b4019833f056a099c4d8809a96cf1bb45f488510e1a1b045b34be98fd22fa255bc55d130d0d2e1a58ab695831bec37c8ac1197d2afe55f8ba897e715745f94e2582a615940bb4e239d66159414792cc93ef157c4fb4b478b322d1a582c17b160a05c26fec92f0b16309a2e1c5c31d2e4302613c4e50ac61c240a99068980b05b46134abd82a605dc96c80511bf92a0e5418f8293ef155c60247b395724ac455e46998d320dac1af87b28d333a0c1b286988f67157c4fb47958f662bf2159c55f0f2903ae15980ea843b08741b4877c9c2b07940734e0f840208440db4e0782f605dc0ed815a9c07111c11683470cbe12943b14be997d21caa454c1c3115137e60b283d89beb229c35881109be7158c893407f8bee01fa40ac81523b52eae4fc8dcd1df52e3e5b48bab08662e3a5a4c67701a20bf460582df08f21ae259ccb3916922cf25ddca7101262eea5a4c54d169137b635686bc9b5f23bc80f4d9f8b4222426c5cd9f1b5e362a6f5c20d1e6d379e15781149bcb057c1a74de18dde40a249bc433126d377637185fd23d100066f08e230001376e304918d0be2311a542ca8522ce29f25e5c70d10a2205c3058f0722ae2f2a547c019151d267e1aa815f053113d6337858b133e13d422789430d16170a6ecc1b70ccd2a3e01583f9200525f64be85c511e22a3a6e9cdd312513696019844f0545267e6d2808d0c5e267c0194dd78d8636ea309c5f10c25375625883469ba71b8c7ff47aba48e1eaa6e8c711184914de8a2863f1cae14dc8af4dcf8b2245444ff90209b9b038415b89b09b970fac86b91f09b930fac82e4dc78bf6097a6e2c4b10b89238628991210dbe23826e1c03704f919662ff8658983330647274dc19cd20edc757437186e2145a32cc62f0cb202346d24db780f20a4a410d167188d18462f886111042181a487c6df0dba0f7a27bc8470506243c40d84f68cbf0344069869e8cb31a5c317865f0cb2035c6db4c2780963cba5fbc11105221f225f0cbe1184d2fce5fb8e2917e536fe03d821102f11f263e48dbf1d8e107c7604dbf884a106c769480582da20126dec16d052536a66d4829c9b3b15648eb46b585223cb2229c5810b0e1c6c6ce86b508a50556446815486e31b8c1b888ee9b771bbc7f24c4f9ece0a6a620cc4115120e444e24c41989e42f46204c099812401c60d4db78bfa36947a2869e9b6b11148534db38bfa19b2224c187089218b221ec43d07bd36c661b8c250b42305a4dbc671001118d682f883a8ac315844db83cd0c6902ee01583f90112395404780cb01b202ec23f4a17a5060a722a4c55d142d14fe29f854898673bb45ea84b9186514fe0b0853e914f229c7c842d386f20b4a6d7c42708423ac26d5c4ab0e8d09ae1358dab085210946dc4dab9b5610ac763426b9d9609ac76f4b37966e0f0a6d6c1ab07ed365e7658f911b2e36ea6d4c62105252d5e5ab83c288931124073439f873e3a92004c0090ccd369e6d492b51b6136963338669011e18ba6d1c05b07f12d5e8e78b5688db11b47624d9d88da419a6cdc317202a01da6cccda107bd210e42183bc9b2f109c7898ede861f03d4174830f0f361cd47f590ca9b2736ec0758e1c9b233c4c3204281a1763d141404d8d807200dc0004d8b9b3210646cd4c3581d6421c00048a7914e4a2a08dc11b1869308e70483c28237046c6114d8987d2424c70946f18de2211c40d83e91b0f1814366890e8ec30f943b04a198e1215940a987808f87286489d87c298bf04dc62f4ccb8992225c168457d89ce15f41e78584998f45d4400895a997f1be437d8b8082ab05547c14ca18df615547c14853897a3bda137c85110a6205c1374c938c0a1b3427f4c8b897a08a448d83570d56471c17681cb1f4d32262a8857498bb12d45ba4b63811a0224170420384063172567c56309ca0d0a34dc5650d352b361f381f890eb2d7c9588b628f5f261c2ba87ae8d37081c4d941f190da048c0f8869b10e9265e4cb8acd0aaa2b3a643c3e110d932163878124822b0e0c4d8811494ff00c438f867714fd317e1038595038202948ac84590ace28b691487fe929f08d442e494d96c227945b6467f8b4212da2bec4e70afa253a009c8491262004a11cc2cb129a08e4516444d91de0aac92a40c58cfe11340624c5b802a06ba0c6c027031930fe33a8f7288cb159c232450d8ab61432342c6fb0d0914962aa8524986315547b143e389d20f8a4c2c70f238909be377826e850f)))) (q (q (ReplayFast.packedGroup 6 0x1c1c192807b00f2267409e81748f5703fc49986430d8a19e4132870700fe1a5405d8569064a24fc0ba8a068177006405d46c5843a253409781e58d8a261a07fc9330c8a19dc4fe80ff14863fe40f2828d115619dc7fc8ac10f560f6408f865707c20874484c70d03f22144589820b0fd20da49328b7483cb164c33b81e50f56242436a928692130c84484835511e237e416843d981c2038c35041e583ca1a2c707897d07b121d63e9836910e9290e499821d15821c3442887e910ea0da40d44a07855e01d404d4175829e05d40ee834e81ff023400c802b0112023c07f91e293fb2b04499821d074608d44e6c12f132e15d44c34997843a46a2499c933147e25ca4c8c5791317159c447859704ca1c1c19286f5131a1c7c190825f140e1ba2072c0e5060a38424c0c265168a2b441918b7c92e715e41d182450486099438383250dea1c7c4b8c8ef1d3525361d18235056646a202fc0a902720fc402f494987de255c2228d98926728fc32286f511b2164494348e78b2222ba46cc2b3074608d456088d78e1a214440b877c896b235c1b48af915ca12d456b48d7972e2ddc25a8b84917f214440b88bf16e5234e56988bf929e455a446cf8323520cc444647af95820084386885106d225345bd89cd16d51df68ab897b2351154603089710efa0da42a846dd874608d456080210f5e46a2010c02106d2265a119c6df0dba144411983e115fd115e3888456837717dc4a486890c7a06ec8a48441126506ee2cd81ba8373166c045802b01ae03640dc9002913719c479b8665214e02843d4489383120e0a0dcc1b907f120ee6ea86648f2b05b40b791588ea320ec6cb8c3d1b251bf6338859b21fe0e420ddc0a7037604d2367c8650d9e36ea31fce471b6a0e3472941bb831204c40dd455f9f6a02121d0c8ef113504d64ab917b056a00ca053c135014d0e462238230833f19c42e08ff10741066e45f8d6082ab00c40cf413b827606c204cc391179d02161ba808506be02647c78750824b157456d4099810a0d7c37e80990dde26040aa8f8f03561e5458b870d10a204945898c851e0e07e4521823507c22b3c7c6863f0fa5049638688591022215c39688510ff606ac377808315e21c440928f830336290a0aac08506be1bf456d8f8f0f2a1c3490c8850810b3e3c2af809902aa2a844c588e7071e46a404282350cf222ac16e8b5905563e0c5fe8b3e82ab2a844c58b3b071e05522afc55f169502165509213149d020e27391d503561bd4338911723722ac404181911e4e040c0424487855e227c8798487070121d65cd8b7b069645545c441e5a3ba07923aac1b70cd1020e27380831ec918fe33c81ab162e23644368f8d0b3e18fc16e8443055612620cdcb1711b2066c57484bf0d4e19f43aa8bfc845b163447c807483cb19e42c6844711261b6436b857f21ba08b40f2868d036e2c9c5cf41a995b6384c5744075888e02f40d486e300e9168e15790f3095645c40d84391985a14345f741ef93222d7c1f4887481330e440f7809887232b2c0f7cb2b0b4607bc1af838f1f1e22ec5a541ef93fa29a47c78275074608d469488d711a62bf432a8973162e1d441c8870d10ae2164396881104521d2c48d91c705da07ba4b9c6ed161a17c44b94a699f1e0e8c11a87512351244e83291b28ddb190c5ab45a3922626021d1c6ed0b460e8a4bcc9cf070e25e219fc327067d0e8e1d186ed1745288612e8fae939b1bec64446ed8746018437649bd87d22d9a097c9bd06d22d7c0978b60937b2ae40978aba932315745af46ed87461bb44b8cb6b06d22b2a376c9710dda0da43a884ee92e31bb41d188bb1735241e5558ca1154d1bb64b886ed0ac2241c1b489bd15d1241e1d189710dda15844de8b888ddb1bb41d18e45141d1bb63768369120d1df656d877d1cad241e7228ada8ddb25c41d186ed120e087427745518aa226f45b645518dda395c2a88aa71322371c5c04907943227342b28b7b1b922ea4483814c939b1c445c844ff87d613fa2b0c5610ca1270e03d80e68a8f15ac2a349bd8aae13ba4d1c9a306be2c7a4d1caa706c62a4a4b8c375074747d41d148bb8abe13ba431ca2106d62bf211dc23b23510e8e1d189fc89b719bc07082fd1bb10e8e7c783a3134630a44de855f160e0e3c5e48c2910c6310c1af8b5309b607b41df4863960e0e3c4318f8306be1be45a98c191875218e38889cd1176306a32ac655071e0e344b846558caa2602233c23d08cd0e8e7c783a30abe47d43ca47518abe2bf20f7c1ef1f790e8e1d18751071e0e344b888ab13860d7c196898b1e0e0e6c4d38321223a0d823a8c3a3159626041c88a43115647d45898d2915991b0633787508747268c7c786c114d213bc1d1870f11562f4a1d1cbc50dda211c1af8f831942206c59886c3177a18141d1856310c6309a534c6c109de484c53446c189de2b2a26dc6ed2306246c36084da9347268c7c78be1134638d49198e35134626f45f581558256055271acb0713473e3c58e89a29b8f17c46e4812b1b8d26ae3398e349347394472c838f1356268a72cd1a909de2ee419881549caf0fac5b344ef87ce09bc38686c109dd394e8d4823d1c8d39467c78db595fa2b6c2868aca93571b144d545718ae246a2097c3e9025d30663219298934b36d460c47e7934a1f9a5f3cbe71e85371e3648dca818b) (ReplayFast.packedGroup 6 0xf6e504836906da279a18ec3a3037308d43d941319582002c00682b904ea04c422d86790b2606e4044808f151e400c241856707c212cc17e85571c3a1c34075927c85fb230447641b982622b040dc821d0f56214440b820b05130fa47b5420ba4ce25ec2404203958246647b541e5899607920dcc1b903f7091402f41b9801a002c2b3888f17260974121829483130d0c5bf85188263002c1d18243048a15442b381310056032c06c8741082e13545fb4131874608d4560800b0dde159c2c888ef1b5e2e4c288813307c224c41e9860b1036206442b870d017a304c03088648017002c3684099a40e026413082fd15a9026642e824316e21c240e78939164e00bc009400b84ea002c0988f75001a0ae404c845b01562d0c4668d7d19521e540758c808133002c0988f75168602640dc858f11f1026600581311eea2d0c0a98709001a02643868851102e062411a8bb1055206e4144858f0c5a487c224831c837302643868851102e062437784570e56485c1968ada82631b442bc820303f6003400581310e12082c5d882a9039e06e2154c261052906e6073923708ae01840dc422d82da0a72105c203046a01848d44203801604c45a141fb801604c41d182351686026446b4131826206fe2cb892e82630e8c12187430b1603168878651095a158c61392df03be2b5414591b4801715e400586d0804314041d1400b9582002c01080c5026219dc0df80ab10ba08d40fd87ab1e0e082c589836918ba30ba0fdc0ab04d906fe0058021001a15a41f9893f1d950626305915709f639242ba908882630314005802115821c344288857102e1fec39681890cf202ac25a81fb225e0f84424885d096608d435591a922ae181c1d986cd02623c1c5d24131852e02ac45184450e3e04c40df8b8a83f7214440b88bf06d2234a0c4c7af1b6903160058021158238c400586dd0ad208b401087ab10a21fa400685bb10ea3b92005cac10d0204dc2cc80c516e20acc3868851102e002c94a8889244a0974727400b8d0203141018137001a002c8ac920703f60aa459386ba80171a0406281370b322dc46ee800b04861ef4190911b017a06244b4400b95820acc3868857104a19dc006829505c6094412e87bd2402002c079867d0c262afa062c599026e1bd456082b30e1a214442b884f102e20a4412872d0c024a5438785f323b6489411a83e107b61bbc1f083e70c064b1426e872506562c4c0628ac68f671c34428881722ae201c27d477d88ae4242340c6f511b219e484b405f80f2017a280c2350ef913ee4ed8ac2801b0034162d1f50da105661e1820f124d010e0148019049500360068043058a190c33b856502a6055c6df83ef197e07bc1d182dd1e0a3fe416881590f510fbe2b28207132e46d41478fae83df19dc122828d05223ebc71289970279061e1328eb2808747d40c38043001a0b1432181ef04a20a341478aeb10ba2d0c7b583e9157e3e1442888570fd2209427d85010d02137409183ff160a426489541ef9d6600320dcc6f11ed5061e0218679001a165c5678651221e24bc1f783f10c4e4b743218e551259010e0dc8b430086003416286770c86026438688510fd2281c17182dd013e28bc0f7858f030e488c2db892100de2b520f7c9fd03de0da43d94a2f968602642ba8f6a940f2d0c38688510fd2205c11a880713fa182436685f109f62eda04cc6f9013127f64c383e9233d0b163228265001a054c52541b980863dd40064043801a0e8c1468eb2801b003459a82c5001a0d4410e89fd00860b14006867906a206e410e89fd040e456409880a70c8a09941d3885d0486004c90382a7041927f61a889fd0156116c13a82b90ad2233465280eb18f927f6148885c86a319e42cd8f88858b00347da800d058a0d444f2cc5f043a1eac4288817127e182c11a922507e608741328a4b052622ac0b3815f16260cc4719435186a2262615987ab10a204bc4f28f6a930f0fa41f38b5e927f0f9c0974351858a0acc132800d026e166475b835112130a4c2cac2651d6e1bd4383832500f20c846108cc686a308d412182450f7a0f84305881b10ae1eaa101c599026e080a162c00d0c8a19dc49f89090b2a44041a8828d05ba0b8c04f81cf00de131c86082c486a319dc4cb85952202081c5b891cf130e262411a829305ba0d541a8816705fa2dbc2f649978db628ba4c4c21d15822f2a4c3c5950cee440419291470c5e1b6c331835506a2053c4c382c50b8a062c88d4987899e136c5b74909927e261c10e8ac1025e0f9c4844987927e15a4455800d05220c841368b95223524fe0068645126719dc5964889856604dc56092951e0e07e411a83e1052626843ff81670a5103fe33988e3133a01fa006d1f5126603fc3838265001a05d433c8593151e0e9c1408695843a1eac42886ef0d2a378c7174695a42e261a140c67900fe1a5434982808f5b115c39547ab9112389a140c20d01ce079605187ac82eb08741d18235025e07944cb400d926603fc2b486430d8a19e405d87ab001a09943838325052601e440081750c823c7479e901b209a1c64190825f050105d633c867d05ba0a7c0308bc7252900363218679017609943838325048a0a4449f8801160a05d448b8b1b1312382448a92731012406c00647ab926603fc32186c50cf202ec2b482650e0e01fc3d5829304ca)) (q (ReplayFast.packedGroup 6 0x205c41f81b9830645ec85384410e8d0696322825d0ace002c46583e1052a08d4111860b0456206c40b8857107e1eac3b4818386d22c4c450855715c2219c51940e58ace282c12e8323005a223c2cb8707014e26044c680c112ba03940a790b5041a060c1118291034a05ec10881fd1eb906962b3815d0b51060e12e832312ba0a4c0b185a8825f0acc0c18ac10e1a214440b86450016008c0d786ef025e07443d6800b004606bc37a83210a6e06e411e8aaf1556069455341b994ba295452c81a58806359c650412f85662b0438688570e5a20944288817001606bc37781b9034a08d43d68645025e17c4933840307c21854465886d04a205b414c41838566002c01181af001a1c1c13283250182060c101921308ae241a101ca5514b2295c0ddc7111941060e159800b035e1bbc22b88471f061cb437d81b88043099495c80211c99030637a84e701823a6c311849881831bd427381830642331a011c00d001604dc1f1802315de0acc06082471bde1bec10182391e0e0e540dd83db0c92104c2018e8884072bbc1598def06da272c8d486fb0e1a216440888510ff62bbc47e8675026e080c1f089a110da137433f88dc8407272c24040c1801a008c57782b3026e002c19b827504162b043868851102e03040e882b315821c3442b882510a2205c1018aaf154e0dbc2f8840304a61e9c30a82f71f5a4b8a101c23d14ba17c49338c870405030657782b315821c3442c8811109e1fc4428823f06d22bbc159813707c2268443684dd0ff619d412b82410e2212dc06085a11465090656f824115e9095e56e8aed04831f4c7bc423f8e1a214440b926714721202105c13707c61c1c132864303c23d4c19285fb0fed008e01186d080e30da41b689eb19622722011c00d00160014159800b00e22b043868851102e008c0e8d1a922ae28e20d2d157025d008e038800b001a001409b81d1034a0f84301886d04062aac5538aa900462aca101c6ef047a0cac52e8a5514b21b4c52b41d180e22b04386884f0fe2215c396800b001a001409b8369034a0f844d0886d09ba0742038c00b001a00143838071046a2744101836917fe46a2101d1a9146e0e247158e2d004712fc6184005826e159c103845908ca282c3ff86e300f6433c0028023056a429a0fec99d22f5074600581b90fa63de409741b993b20da41208ef714650696006800b046a01c4560870d10a2215c40b872d24ce04bc52e823d155d04be1b48af5147632c45844071826e0f8c383804b04ca0fc41928071100224b45f48022801b0034005821d025e3004277400d801a002c09e83a3022b04f42c885671226454428c88cb0dce13a424c8223022904f62c88207026e2ed4232400d801a0acc09e8ac10372002c1d185990dea21ba09ec2b300161c1c09e8235048e274432181d10f8646a209ec6f500160e8c2cc81751bde1bfc09e83e703fa451c3b341758b3204dc321826505323014470413d91fa22ec37f404b84ca04dc4d087ff004343c4780400d80160084159813d02ea012c47e8def0df60032025c2650526166409b804b180a07048a981631e0105d600582b3046a30048d4413d835e2532010c00b15821914159870d10a2205c01087b3046a04f400688fc827b166409b829d00f2301451691528103223c2cb87070101002e8fa800a81771fbc07640a78b261c1c2b3888f0103263458082691415002e00586d0801b1c3442c881110ae1cb442887d50dfe12ec25c8b4d07ce201c1968469034a0ed40408ab31166322a005c00b001a09940538295048a02ec8e78884817715e400580a70cee0034383826513760a5411a829b01761adc34886bd098e01ec07fc3a701cd02ee15987ab10a2205c8ed9294814f002c1328eb300161c1c1328325001a02ec07f8207236e317c09e80a710022ccc79e901b052d04f600580bb13ca03fe05d800b04ca1c1c09e81e502ea0e9c07f869482eb264409ec97302e902ee005870704ca0c9400680bb027a19e42cd80ab1caa080c2b487cd1199080e2cd870703c226843fb86190ded04f605d800b001a26243838265064a078475b81370b322684832813d0b2a0a6209ec6f50e3e0f5c4ba40bb80161c1c13283250c1a003415c83370566080c33c820b0ad21f3409e80bb051104f6750827505323a4403c821b027a095c71e877b0eee08fa144c2650e0e0034122871f10022ccc19090ba841728fc101c00b12e61b12098c3a3040626ca005c6d1001604c42b28153001a36fc1058677239e1adc35e84a5162223c42ec86db2239082e005813102a615946df800d04163dd410391b7236a096c03c8b110b6a039c13082a90e462b5487e823507fe451480d8747124219b414b8abf0df218445f987b28417002c0988a19197e115c144831d0df2105c7c28851102e082a20bcab7101d0c7622b897b1c861574378413182621b42101cded05a104c60058131001a1b84101820715de4b241f98cf31aae34f41db89868407002c00681310dc22b041d18235040608744e642038016003409886e10746091412186770d7a131c35b88e70d42396c06b89ad04c237946d74131801604c462f831d129e080a18ec00b0262317c10e8ac1127e1eac428881724ce13ec2ba8e4282632b04005800d026237bc2ab870d10a21fa418e83db0806104450783e90f1d10462b3888f0821) (q (ReplayFast.packedGroup 6 0x1cb440883e11be621b46d880c30115029e18c8d0c80531bbc014905d1501000637a870704ca0c94190800103c20a6403c8cc68003002c00680a70b161c1c132832501f6073c48b83a501360a7c52590b5064236c42dd81af0dde37444258811108e1cb43c8881b0e361bd408c81210dc6140c092801d17d202d43ad82170002022c70d885502620b346204131847a180c90e8ac88117022c53140018002459c4e041259b6e23ba090c61700fe453a08cc3e10a0e18142f78a9881f7158c0a640a784ca06bc06e8dd1122e292c00c80a681bb1c1c37a84e7135219ec2fb80d586421ba2053d0f10a310066377884710361bd41f086050bde41f42828b19014e2a2a006c01906a200640068243048a04dc2cc87bd240225a411a8f750dea002c06a80dd0b321ef41f0800b115e376c40e87c707c230dc6268c171dd62f5a06ec4d10c8a18041b9869705b23b8c76e8e211dda117c5ea40d5826e166412282430f7a0fdc47786f51d35003600c8f750b321bd4005800d0b7636c406a89330c8a18041b986971dd10356132890880333ed400c40cb983a2f3460684b9050d006600c86f505e1030e2dd8db10c8a292474a408b94f2299c0908a890baa0edc3a540298dde231c82e8b0a8033002c0148019151500a609b8f75046a2a340148db11ba240fc6dd8f430fe61b0c36685f107c226843ff854b0046012a014c137122621b2011cf01027e149c60b4019826e166400586ef0046152c28c913107c200645468dd10051006609b913100163dd42dd8a8d1b6237448488019107e2c5457d8ab510a62b22011c00b004600346e88b190dde2a34423881b118e08f48ab817500970f9c5e64029a0ba231c0ba8b0a80473dd400685bb151a36c46e890911016006458a8afb06ae2b2200cc8c7047a0f8474a804b0c8900367ba84e70185002e0068895001a002c0458e048017002c00680190052093406580d5113a157444e8899003200a41268089011a46dc1d1883d0586159417e86fb07d2008a06ad1b7074603540c381be81ab02242b38899011a0b0c2ab82fc819700340d480dd113a156c06e800b019604c40d240cb801a06a406e889d0a1a22e42cd812505fa054c04780d501b2035c065808d011642548238ad5023244ac13280fa824b166c37d870d10a21fa447f81231969037600681a901aa475475b80dd10a205142aa8124835323cc4624145a3aa035438686fb024b309c17e40dd801606bc3be40a7847a231c06e8188810309944ae400d801a3e3c040408384260efa040c0830102029c2a4836b18ad0206005808113ee029a062c23d0311029e0058083024a19540a24083814e020c58e40a7801a0b6c0418125001a002c4d3865506c21c3442887e90352029c4468a6e8107002c041808113ed020e0058081024a020c32a80c515fa2ba40dd8af0818b002c0068125010619544d380c5014e1c445414083810219540dc8afd15d232848d48947046a020a0dcc655014e29ec5398ca123521c3c11a8a870107020c1d141898dde1b3a0a2c571047504967da800c818b29dc0538af08143133c33a80a1112d029e1c6921280e31c1c1328643177d0036368800b001a020437780a7035e062450c818708ae211c062881b028a15740388aa4818b0da4062836902490626005800d010206240d2c00b168605120c4c0a700160034040813196860da40d780c4814f0034053800b026204bc0a98565030e36fc103869b04b646d43228b1100f216d412682a901cd04c6006800b01022d0c0988145980246a44ac80c482630034005808116860da40058c01018b26f456d40a78da2002c0068153025e029c0d783a3046a09348d4854b0289029e00680c5014d04be1918a20818b054c2b28dbf030e081c12d8b110b6a039c1308eb2814f002c00680811686002c31f4081810206fc5fe832304d23eba040cf750e1215841d189d101890036006821d0f563a147b540719c8643e452940238e1a214440b81f924de2c4a006c00b0102091c00680710cea008c2cb80a70ace132450589b305a204c43d8801d005a264c32480c119964bcc2e240a7810237bc37d85570e1a214440b8023001a002c47e80a707b6100c292812f03ce0da41659156825f165c27383db11fa216440888510eca205c097915707c225540f88238814f02046f786fb0016008c0d7800d0dde0624053870c83133f0c060408180e2003404081838dea0862040c08115820acc38688510016008c0d786ef025e0f843d682b301022b04038800d001621b409c8189030608d41268f07044608ac94a418989ce19d42cb826104ba38a4312844312862c9a0c1c8cb1b7a21b2097c1af04dd0206038800b004606bc00686ef0e0e09943218325010203042a587ab014f1eb44284071825e37bc37d8023001a002c325855700e2029c208840307b501c638688570e5a06bc47e8071047246a2097c2750016008c006812f0ace282c12e80e50c8a069414a82350446060c3b4888f08261914560800b0b2e0cdc3868ea11d56214481a88171f5a182c39883e103121d420c1c00d0ace282c1118227046a223c20986450016008c0d791a903a206e41f081828373165c0c488a68307159c005800d0c16205c41f81b903060d3c568917b214e11040ae91510cbe25f40a385ea83a3002c0d791a91c9a41bc1f08ad10c16) (ReplayFast.packedGroup 6 0x16444c5869706e619142098ed91dce0a64062901f001a057c1198e4b0a423042011c00b0002001401185670b221bbc62f85610c8a249403f81390266026c24c88ef22a20f841e98931018203746e8884b0e5641748b387db107e2f3462589ab188d0376130856722a2164437a88d512860c842d783d101ce0d346df40c18ace0a5414d823500f6057c1a780a71ba23d0a053c8d50b5e28d204dc0310486419460f800c80ff159c2c8901f240a14642748dd107c229441fb80a71c6e01e471e84231b1d008e2b385910e0e09944c68325004604e404d40238ace164480f851909d21c7c6db83f6800b00040058023000a03742b38a0b04ba03040918a8d0c8a0a5411a829b00f6057c1a7852901ca374403f40e5825228d206ec567141604bc0724023801600040118a8d0ace164432280cb09ce232c09388d51226250c2d78295053a09844e140cb9ba2012a011c0c1027204cc400826502462a340658dd101ba008c0af8a4a81bb159c13280c1027204cc40087070b221bd406e80fb00f6057c7808dcf0c821a4c47883a881f7099408a829281bb0994383834f15a2057c830829281971bd42738e9b12b503062b391e1203e00140608a0b01ca191412e829515a2088c545829b1fb6032c34b83731c423ab415f8eb881971b8c1d289b6818348146e885670b2214641f08a8d0052407c27485670b22146413283f7122636da002c005027902a63228ee0804709940118292811719d45938cd70cea2c9c073861b0ec500068fa8000801b04e424c892d04ba267a000c001147e003200cc4e912910036054808b0002003406e80c10cee00646fe8e8b07b21ae200cc00b124a1bbc3978139024600643c3896701960a7c2f88119129637a200cc677155a02bc00c82e2818303043c48133027223442748031064213d46f340dd8016000404580a901ba1a5c268864506e630cc77140dd826604e43c4832121e636ac47540c1826604e424c871f125a1d72054c001011604e4099880101371c1c37a832114fe2782045c001011619dc06e859707c6030404d886d2572312427580a901ab2294019409b87c2002c060800d124a026a060c0dd07c6000404580d501820fc44968677090e0abc88d826d03c6028c2b7875481bb000404580d50242003400589250dde037439780fb10da36c461b89c7182e2ecc2a9838a823307d45e840fb8e5e1bbc1f0905d10410376000808b001a037443680fb06420abc1c1826d216a16ac866817081f7091445540dda402419406e862f126202f206ec05703e5035633b870704ca190c192829511061c7c03d83e3181d0316121825d0899030e121875c81830f8c2cb92b90dce13ac38f805f0eba0dc2045c001147e022a053c6ef1e8641741988b0a81170004006800b0116029c34b84d10dde249432283730e5e390477188471dda206c58a8c4b0662455a053c121001619cc26886ef124a191405383e110da16ec6e88db101963b8471f85f11dda36ec1988b14814f1bbc4d48dd120ba032a045c001001a002c377870704ca0c94492808b1ba2211c40d80a7018603040628515032e145a061c2650dea0f84832860b046a0a4c03c897107ed029e3838265064a00042fb80a701860316274871f0899030e37a80d481830994053c2451b6d022e005800d124a000443683e10116026e8b38c508117162c37a8600804708d485e81891625006611a807e800300640d5800080330004005800d003206fc0d780230116048c6e8807f046a030c545408b801600340008023003206fc2dd81af0dde37446d886450052211c71f83e1103639342a5808b22ae26fc615838b174d022e11a833101862902011c0190046022c09181af0e5e01fc11a80a68117165c3c486711c05008e27381bf035e0f8c95c841307c219140148d67004339fc62640198e0e099419280c1035e00640918dd11516031458c40198e0e099419280c101f636c46e88597035e245c52580190b2e008411a802280ff1bbc423881b22ae06245854001801a002c000807f25ee026c06e808b138e30dc5458bd7046a200a06ec1af009700a406e804a813704cc09c80fb0c8620047a98031049a4a6203fc001001600340d7807f01360464090c12f09ca158c6f98157157904660d786ef1ba2032c06ec6ef108e206c014915702620f9c53340cb819630aa04dc86d07c2244c90180290117271c58c8a8b08ce2f5a03fc1af0dea1c1c13280fb0c860c940f089bb00fe36c494c82351226008c38d86b520c226b4627801f1ea643f40a7809a80ff1c1c132864313a20a52000c00d001606bc000812300fe191406e8dd10052022c38481cf184d022e3778dd110962044423872d103613442dd8db101163b840988eed03122c5206ec645027213440538913049a2744465803125222012053c645035e029c01483e1045a232a03fc1330272048c0d780dd1ba201fc11a8189163101fe40080dd0dea0c8466384e90a121c74133867a80031344006800b035e1bbc0008235122628446f9886d0b7636c46e88847103601fc322860b1dc2387c8ab8461179901fe0d7886d1be636c411a86f50e0e09941908a4b216a008c38d8f5f1eba09342fb807f003e1ba4562850317ed008e377886d1ba221943fa8df30a2e146426e854b1bae008a000c00d001606bc37780010c8a029c423884b0052))))) (q (q (q (ReplayFast.packedGroup 6 0x19d42c6871d0db208c48e7807503562c94133807f054e0b54119407f8db6473c33a82df06fa028c47886b90992131451a81b11656249452f8b2b0e5e01fc622401b84ce19d42c6857b087e006c38e86db1bee0dfc1c1892101461334132401b84ce110c21f857b011e163433a802d00360ca40968df70706248415380a305c6030c00d824e84cf163462d82670b1a15fc36c86750e39099e03a801684cb19d416f82e316420aac4b44261933a240a12ec001254a0ef212dc2a7073a0e0212bcb0304a7082c41a425180020e12052c0a505bd093e6d68e7c849b1e0c2e78e6283eb1be40fa42458962396a120c5df178508fe43482f50f2d08ee50085ba84730b24075423799821c72119cb27254108b693d865c843b00042af87e6841700042af42078dfa005205dc0bb1625080e4388b1483fb06446d241fb80022d72004c69706063bd400441f98c6a09aa0fac70116b907ce1b58a9283e30d741b28ae683df28741af89de83cf00044d18ae71ed22cf20f2c4a313c5078e41880311bbd0786000869c83a30ce43c241cf800209ca0dfcb5b0abe2d3a0ddc56b0b75026e04d8a40837349fc0dc8237175a29020dcca23046e29f20d7c085175a483a067d2a11bd6033a0d6c1eb124106a633782af237609b438192f102aa015411383271ebe0a8c25585a324bd0696000815a830f415c35c418385d209dc94d41758abe2caa0abc089011e120a0a9cdb10abe30220a7c00106e905360008b2a828b09ac85888a6827b000445e41398446093209bc58f0ce2111c1c88881164a1b6437185d9113502de2f98eff016e1ff2098c6db070504be379838f108d04a679e929f14a211f2093c61f1b4104966e6819313f10486252869e8233167c8fc411587ba369c21084271d7d03fe204843c81f7298460540ed939e25e44ca40dd8e222182000c0dd000247d41f640e58bea261206ec0011889031625385d281872c9c59040c189c62242000c001058902ee4e0812b17e1029e0958a1a813729b4095896e8097028c08540298f42455a011c4e30f71002e83783f70a2900062bc80231f1e002c07280231f1e008c00080c30052026c33b80a7009615940ab83ef03de388c54e82e2814f19dc19086bd0d6e131c2678a3521e6093a025c00b0002008c061802901362fe433b8321017607947fc804b1e0a093c053893509620ff432b82d107c2152c2bb8c5081772bdc0628b18814f19dc19081e51ff2012c094824e8137008c06180290002002c5fc80bb03ca012c0538b18809719e42c98321055e43cc4d8889f074a28d41068441072e4132014c0c30642008c000800b0052012c0a9812f0aca286488e8dbf146a096c2d984c7040e15045ec8f350bca45142578687175500a606183210046000400586ef0182054c2b28a19223a36fc6e88393146a1c54014825b0f6a026c1f481ed16f20ee453640bb95ee02ea061c0c30e0e09940e78023030e000400586ef17f20374140872f10ca1fac0538e1315cd029e39783e9014d03760058b190016000457b8bf9018b029c36386c9182e2f5c6e583311b11030e0c380010183002c025cbf916320fa4377877f00962a2a05dc64507e63564377905d1616029e3778f4310ca0cc440c87eb192502662f880dc8107137c2a788b4804747d4011407f8de22fe2038c3e90105003626883f30ad20032011c00b004602ec0618001014e24945468071030e0264060807f156a39cc56483b50ebe20345a6407f8be20cbc1c38a0d0ede2da2038c00b000202ec01180ed00fe01c43f688450181012e11e804a817703140058c37001600040118bf900e202ec62640718e0e09943218883064a01e403d80710d1e1a4407f40bb81762c62076c3e9014d039658c83871765037611e8dba81970154036402380460316000800b07d22fe204dc3e917e9020e37780cb10ca1fac423881b0c0a1b3407640238002002c011809b014e020c061407f8186029c062807f24ca2b9a062c32f070e45545c340c395f60e1c5cc4083951a0ae413a80c3070e233c04140c39202020a025c4f70d8e1b244438608804700040058023018630dc06585590095030e0058bf88047031401180010016030c61b80010dde032c423881b1b0e152c0a68c0281971b1c364840b01d9030e1328b7915b22f8c25f876d14da3acc5f186ef17b60a1c5ef916700ea2fc205dc5590186499c36480bb103903160058c5281871bbc141833109ed03065d383871615029e5bc838715b1026e5d783871629020e25f9133243240942ac87c5101620fc8e3842f0bae1aac03180f5076a072c0d640238002002c57b83f309a230cc01186451d8d008e005800104ca008c759856880ff2bec66f8ad880971bbc423886510361fac9338bed231e2c2a011c4d107e60534006caf7180630cc761400587d20f9c5dc40018002020c00080050306000400285910dea4a1c0058001000a0034132825d15de24942b38023027204cc24c88ef22a224c406e80ca80472bbc4929205019500362b0800d0046159c2c884e70a52053c0ae8ae280470034025856700464542025c5610ace164403d816902be179c2f6834f03d6131c05385c48047244c149400d95de24942b38591203e481428c84e91ba2244c1fb80790532190c02540058002002c002802303f6159c447892d1416030c097825d0486) (ReplayFast.packedGroup 6 0x6e468342fd86762ca217bc20703710bd62138d5685b7016c80d42d998da31dc3078c8285a31bd421384211a9a01141e78da3197104ee09d85f70955023e2be89a0811b023404790a6859b164c54742cb8e222932057ce7d015d0b166e083ad075e399a14cc1d5053109de3588276845715cc31540598dea3cfc11580590a2906ce0d986ac84cf1b5c5ee423f84ce08fa161c26716450afe133879c857b099c2d342bb84ce0bd2159c2670d7d0ac613392848553099c95442a784ce2e0a151c26709810a661338fba852f099c7cb429584ce21aa144c2671f31051e1338fbc8243197c34b8121094a051c39b4287842610042b3814109462692141ca2b03f709d410381fb06ba2c620fdc275040e07ea121c57304850a066128af1000229aa13bc66108fd09c637184ed1b2107ce2988f3c83e30a6c6ca8a2b053636545ab8f8f00020f0c0f6869910c61be4514870d10b2204425f85d6814f029c4f641ef83e607c40f741f3800207cc4fa426f8a5e0fa4888426b89463852134cac912fe024c5204267800209a4133895106d222c2134c95106c6099e133800112a2157c46f835f1191099e45b895100020d7c46d426580023bd209dc673055e04ea105c20b029d097e65d8cb30d4a330a06bc08d011e035c06c91c284af0f348894255931e0b72127d00f05c503b6492808501d9060e07a82e91eae060a04cc38d013109263428c168287017400540af87e60fe402b8142815b02b482880ae84870b8c02785cc848311d42684027804e4802014c23d005108ce1c79166846348042878e06845f27dc7c7814c845b0a1411c422b80ba4182016cc4d0002157c09e4027805a009c505904483e700040f98b3c81ff17e407f421d81ae136a10dc1090481081e10e86d083fb090c12f41c584ae2c52003c693000d06be00089dc832300042de418f860a2d2209cc00114bd04de2fb8658826309fc187412d8a160fca068c001049102ce37980b2819f13c40e240cb977626ba04ecc81010f359420e8d5680ff17cc6f0407588b60e8a01acb2b171e16f435984331bfd00ce6e2902d0d71006e00086b2802f006c0198675002e1634103818b026e021a00bc0330b1a006c00b844700fe04e47a889610069005e019858d0cea006c7a8801700ea14cc043c71d0db63d7203ac01b0066163433a8f51217e00d633a80351cfa11f200bc58d0cea005c04340358cea39f406584848067163433a803300fe01d400b84430a6600d203ac033123a163404e8075099a03840c7813103ca160a03ac09d164e00cc03f80750b1a19d4045839d0da1027633a858d090611f402b8033003601fc06887630d721af409686210c1a032407483e11fb601d4351871d16a2027469b8d2b18f6346c15d827f13a9027604e88e5084231c204ec09d1a2e1084636409d84ee086c17482551fd61e6c0358c6f0842349a045c71d0db60df203fc6750b1a111c6e982bd0456429c33481fd031e1b8c34681b7164e15fc04e80ce80eb19d4019858d00ea01fc37088f90d6e1af404581311c162c9a098c18f15e6250a045c4cd0b1a23c41828583031e2c9a03fc675003600cc06880750b1a190c03f81ab0e3a2c9454786db06fa0e74045407f806601d40988b2b00fd04c63218675003603442c6812d0992131426686b111f228d44b1818f060e2c9a096c67519ae1d8a068c18b02622fea03fc64300ea006c33a858d00fe120c23e805719ae1d8c92286d9046101fe03a807e8187223c54b407f80361324259858d0cea2a343df876b00fe167c043d0ff0afd01fe3978c37140a3e0203ac0330b1a19d400b857b006b04c438e40338356163433a8033088e006c03a871d0db627e41588e0d1bee25b421f803508861b6c6fb837f124230fc36d89f9003a0ac40468b272076190c1fc8b2113260f0c36840758af6005a01ac6750d7a006c01984470b1a19d42218075006a0ac4117808d1bee2c9a03ad0ff08a500d648882b6806719d42c6871d011a006c33a858d0ad6116c36c86f512864374118857f03220de401992a1090a132426284cd164e291c03787a905ca1adc74b851b006a1a8c13a86431e3e01d467c8d3f1a6a3444699821b045a493a03ac0751a32325468b8cf70cba1aa4394407580ea01fc3a28c9c80ff086c03f877b0f32493c7ee8caa80ff1f2c39e865d0e52327a03acd0f1a0233fc24d9030806b146c36b86d50db6192487690750a560d6401a8caf007e341a01ac1b9035e1f9a019c6d921ba0de42c6857f0462250c00d8fdb0066132426284cd00da18c403787a9003e00d474b8c8d0a3619d435b83c10da21e4c03a8cf519d6339c6718ced0f82339203ac6a304ea1e4c03a8d3118e21074699407580ea350c63b8d691aba345c0e48087092e09c203ac07f00ea1074635407f98ea356c6a78d411a2a126c04381c904e101d603a841d190501d603487c1093634646898087047d00ce36c82310dea43740c88a9d00363f6c1bc858d011a19d4351856b08b61d8c23e80d10202027435c86bd019201d4326863d056a00cc1e2864904ea01fc061812d0ee232ec2108cb8825b31ec6388c7318f231dc043848b00d208fa061c7310e721edc39384391a6a21a46a2407f98d233bc2108cec80eb1bd447482b6803719d42c6826700362c948e7807505c60b7405182a70f522c9c35c40758036)) (q (ReplayFast.packedGroup 6 0x1c5c04b80db0262051c6408c7b0c4e18841468c7719060b8c63584190d4a31d40e28251208a015c1988fb513e5051e09882b901b6025c00786f50e2e051c3138621051a0b8c58781c91af2357c176849b083a108c5aa8d5105e60eac1d983f3015e2a44398911108b60f146b587b70b4a10d20e4c4211ad20bb43528b55075609420a3c00f01b6025c6ba81471b0a18cc10a414784ea1b5c36a867d039218da098c0db04ea025c00781470262189c3198d751b0a07260e48a311a15072635282ed0dea109c6ab83f313e2116c3a28ca88263003c0a380db012e0854310828d161e04c46b484211af104c636b86f50e2e04c46af849b083a354417983f30e621ccc22d87b70e7a1ca46518a910cca35ac7b383cb086e193c695414781b6025c0078c8118f618841468c8318d604c635281e10253094c5a040ed801e192c10a40db81da025c00786270c6635d406d8d8481db003c0768621042903b636b86d51739036e35281fb1451025e0078d3d1a6e31c431384211a6502563308f6680770424491402d9a161c5c17182f6801f003c016803b012a1914325860d04ea036c63e809718ea106c50b8c76812f31ac63e8c710e321bd438b83f308ee116c54782e318c2022c39484c309961cfc4198feb01ce025c074c30118d9036e016803b012a192c3228a1704ea1bd407481291a7204c46b040959902342c6be80370251016e31980db106100ee01d80418786053a007c041001e00ee0b28094801f010401d8c810c9600b4635854b001e0a4c1e086f518d231645bd8c73039231c413a82eb190231543108627190631dc24d80690a5e051c16386f0807700ec1de86d0807700ec016829c8077016c020800f005a192c076803b02e2025637a81091e52178c26c856909424ada01dc16b142e0f0413a86f51b5209bc04a8d330076353204ac0951a5e339c69f8cc909360be414a409580c60bcc398803b1a8233ac6ad849b057500ee37a83f3208a11dc523819505e61ccc39e803b012a32648618c8e81db03b432541d39a66350c67692e5193903b613a805b00760104007802d0db62d140b28161077a285c6d480ed1656074c20e8d411a62356c67581c9057d074e1de82c519720cc455a40ed877a1b5401684b30dae1b6c37a86eb0e2e1b641f083f3208a11ac23b92bb1276199417180ed152a2cac4dc8251150a39945d9405b8082003c01686f519f2342c67d864b05d609d450b8cff083a33f41f9846b08ee3404648849300b633140b283670392338a02dccf905d6074c1b3404180b600b437a80e9008231f469c8d61050a04c620e8d5307e611dc22d82391949010637a812918e231cc63b82eb00d2106c63a83f308d611dc22d8c7918c2124c02080ef05921d3c0e481d718d23ca463f41298dea10a42118d4d1a660fcc23b828508b608e464e40e998d633fc2118d0680b7003c016805b142e192a04ecc71085234c2045c6f5163a30e202dcc811afa00de25087190e2e0c8483f930f0a36016c01f8236801f04c401b86451902352c6c0808b001e35f421183211e3e3592007cd3d190200b4685828505d61c6438b85e319e6003c09491450a6235bc66a84950529003e640802d001e342a045c02d006e19146408d0b1a9634f404585e3078233cc1d8809d001f35940078086813b1bd45bd8f1f1aae0f944c38b64811704c401b864519021c646be84231aca12841d4403789a200b438b803705c6040c23b84d90c8a128404e403788b61c6438b803701160d14098802d09b219140748103190234f46858d4b1b0232a46c2806300760bac0eb82c910e500de22d8131005a122425086450632320469e8d0b1a96360401b80ef0592018c17581d70e9d04c63228c810262355c043842922c235f20f8c23d1569012618e8c75009231aa098cf1f0c8a00b46858d4b1aca3ca4007cc81007634f414282eb0e321bd438b8cf3039204c42498d6f15220f3c2358ca907ea003c11b4131990234f407a82b2821b1c0c123402d846a12cc0f8802d026231d408683ff09420cbc38c86d50dea14bc888860b103a1f1c3f7842d0a9604e42a781e7007e32dc78481910f0216b40ae85e6821b34c407a81fb0dae1b5437a80871a9a0a34322880908463454306867d1aa60ba408690e5078633ac3b982510a5e44441db902501a207dc2ed81cb1aa904c637a805d261e04c463b83271ea20ae41f981fb08b60c8a098c13100ba0a6c63c83cb092631c4987802d046a1c6436b86d50dea1c5c1f98e7d08b62a3c23b8f5105be318414f8c81051a2024636867d166e0bfc128852f2222409440a80d1086e08343e888a882631bd41f9802d064e3d4415c805d261e07ec36b86d508b611dc0758c97084632a4652828d0c8a20240868c950c1a323c1db8130864f0174940429b8dea0f3c23583fa849f017437a8717048e055412583fb08ee093a0f8c29b005b091c02186d70daa00040fd86d1040e210c59b8a230c9607c431c802c85371bd413783c3077a0774084832700024c1414d828d04420c04139882f0942039a14dc3270dae1b5414d832f09422022197cf8f18450c9e1f087190e2e1294193832b20062cda195c6f504dd0c9e1928f8f09ad0c9637a852f22220fac00d432388ee03ac64e43218852355a18ec03d007633f218ccca9187a0272187c5dd1bf50bd64f882f4860f) (q (ReplayFast.packedGroup 6 0x7ec35183ab0786083c59b81650036016c17282ed20822a6c50a8d7e803710a469c400380ba004c00786a30daa1b6400d851b0a864adc2508077000600f40fd85651f360cac1d583bd0786083c0ff803b02d6039c172830100b633246888cb31a46075473d87572165016e07a8d9a8007003c009805d0daa1b6400d8543256e01dc250851b021234c407a81fb000233340ea89051a2a016c6ad82ed093a0a6400182b28213004c00d92b70dea3c7c1e68e7d142e037e103828280ef128437a8d3b03f6037c22d80771aaa27c41e68e7d194e08e4684407783f634ec07a86a30dea00f403b8d810e721ac43938d8305da0c5c1d5826e81bf1bd41f983410212355200dc05d0026003c00d80df1af6047c6b186f50ad2107426483f31aa9047e00086f525a615a46aa84c91f1e2cac57b40df8036017400984231ac64b4c2148d5480370174009811f0036037c2118cce81bf4b4c2148ccc8037047c02e8013001e1bd406f8cd3003615a420e84c907e6333208fc05d0026003c38b81d501be147c2918001003634e46b089051a3a078c80086b680371bd42b484b30dea13247c7801b0ec2444206fc01303de1b5c36a86db0db200040f39305262a0ef40a98a95093e06c202ec7190daa1bd436c8c7f00ba319406f8c7d0a86147c60185e70426079a06fc01301be003c37a85690992178c1f98c7502130f0c19240df80ba31fc00992b70aca128428d8c6503aa1bd47cd80df18d205ac7d28c6308b639ec3a987590e7a3e7408f8c7504de04240fd83bd03fe00ec0738c6f0602428c636411f98e21bd44f883cd1cfa31843948c6a81bf31c437a81ed076e0f0c0b88b7b0a5e0fa416d8c7480bb31fc009871900ba31f406f851b007e318c016815d18d2179c2e580d081bf004c63f80df18c600b40a740df80ba31f40008123007e381c28e802f1e2631da02ec16102ca0f0c02e4085810a301a02ec52f0dea444406f8c630e32082c1f48c0718ea4c6c0e040138026017408f851b0392319463e804502c2318a0e4c00f144e1c5c35c805d023e072428d801303ae35c40b080451975075e0078a270e2e1ae402e811f0392146c00986d50db2108421381d7019214fc0228cb883af354c29881e08393334495b80c9084e333208fc05d0026003c38b86b9144e1c6437a8127023e319463e89e90ad1047e38c86f510f615a42f4816519a21084667405d801e017451387170d72072409381d703c2004c37a811f18fe31f40f88c76823f289c38b86b9024e190c37a811f084235c46b981f18ad2148c0f7cf8f03cd047e00087190dea1c5c6b18d611a6607542b489050bd208041088d17060609cc08f8031072d07866a68d51084231d20ebc00f144e1c5c35c81c9024e1bd41f08df50ad23e3c13741c9839207840eb81d51ae6109c63f41e19a6e109c63841d78dea1c5c38c800f00ba289c321813f256e451435c80c908fa072457b92d10062146c0eb8c7b18f211741058bc883af109c6b98d6b092a03b41538d1a8393003c02e87170d72289c09f92b725a200c4064851b0c86354463a8d311aaa123c0ea82a71a2a03b618181ce80bb04fc00787170d72289c02e92b70107187c324405d801e07bc0fd8a270c921c5c35c868900ba081c511405d8dea081c50d80831449004e38c86d50dea1b642a585e5002604fc2a18c028027004c02e40cda63a03f4638405d8e32152c2f2800f0dea31ec066805d1975033638c854b0bca1c5c35c8a270daa1bd436c8c031a4a032429f40138e32152c2f2842b18fe31940098097005a318a04bc6f500bb00fc28d8c02805b05741e140138b920342007c02d012e0a4c37a81c903ae31d482283f301da003c63d80fd012e31b401682750e321c5c73e805d00620f341e78f5118ee120c00982d5091a107c54e8c6f18fa320463186450c1a000402280cd0a36070c2b4815b061e31942918c7e83af003c0e48c7b01da1bd420c8c771902191430f8c830d4a000412881e11f6a0fa40428bf4839303b40168275012e003c0eb8d1b05d207246a88d25083a35c46af8d750c8a183430f8d51007a4c7438c86d70e2e1b6400080770e623eb412c833d19a207cc8b281651ad611f43328585078600d20e4c00f012e075c68d931d005a09d438c86f50e2e0fcc8228d750c8a18340e48e7d00ba00c41e78f510906004c16a8a471a5632ec7e98779210d075e076802d04ea025c37a84270842075c68f8d151a2e0fcc4f887210192116c64a8cf71a420bb4352874483af1084215842701da00b413a800f0dea072451886450c1a075c9498d530002187c6ad86a504a207847da83c3010a05ac1018cb683af1c6437a871707e6411473e805d0e4200c41e78f510906004c16a873b1a4e32e47e987791f6107260168097052503b60168275012e003c37a8d3718e2344498e80ed0e623eb421384211a6234cc69e87210192191467c8a7523dd03b62138d310dea108469983cd13e2368c61a402d801e00b407681c90c9635d20e4c64b146100b601680ed8c963202016c00f01da192c6ba82f50059036e06d81c918d609fc67b41c9850a21da06dcc7119f209ec68840978e2e025c06d8647234e043468582dd05ed043638b82210219036e06d80970c8a0a72098c131061a09420a3d05b078504c60f88ba081b7000411080970db60c5204bc00f0dea) (ReplayFast.packedGroup 6 0x1b5c36d82ff002e37dc15b8915033e31a42e381c70545018e13a8003001e1a8c38b82b915d60b7414b81c30f51017637a805707f2003c38b83f308ee1ae401e82750e322a3c82280031ea20a3405180ab05aa31b44788a4718de31cc48f8c6280b7012c0098033007a09d409f86f507e6116c63e804918ee31c400786a30e2e3184077805b0d72320c4bb846b05da126c2b48c790e8a146c63590c91cfa3d441468c6705be31b41bc84f90c51016e63086f507e6116c638800f0d461c6438b86b109060f3c73e80af18d61d1417482e718da0254637404b8026320201ec649190100ce009803d03f600ca01ec60d0dea0fcc6388003001e1c5c23b80571522289c35c8c7b07f231e432184b10d221884066848b02aa31b463582b10386071c48a8c6880671bd41f9845b0026000c0078033007a39f40aa8643261900f637a87170e320fcc22d80130006003c36d80331cfa05541e7864309061adc37084cd0d2237dc4a2403398c231c400786a30e2e31ac171874505d20b9c1768c6d18de320c3448f668027000c37a8033095a00f40248d391aa60fcc4f883cd0b7e116c6528e7d002608e468340498006003c38b852b00aa176c51381270d7100f601980030dea109c025803d1a7214ac2ed8568807b00cc213804b0006003c07a8049099201546be86b11afe0bb402e853919a600f48a2887f0c4e33844268d1c807b000c01984270096003c02484c900aa35f402e853919a6146c3588d7f05da133422d80f5007a1a8c6b683c906560eac031864904ea016a031c497000612b400786a30c1a189c3e78d1d0c9e052469681ad1a910176007800309921c6425686d91e7a08ea02ac6f50a5615a2025c003001e1c5c51386b91ae214ac0934049807a000c019800f0d46086c0258d7d19e21ac40248d7e809712b438c86d925fa14ac2ed823a8067000c00786a30dea00cc1f980870036109c01e841d1abe34cc10d86b119da35a4024c2ed04f9006e37a83f30036021c001800f0d460784698821b0bb62f0c3588ceb0206356c64d82ed1b8500ce0198049083a34cc0078087084e357c3588d6905da1a8c0fd841d1a6600f402d83ab0655012600d80870dea1c5c38c8a8f0006003c0f08d311a9a176c26680f50d6215a46ad851b0a5a0bb424d8ccd2192336c135804904ea0a1413f8cfd1a2a0bec0864049999a34c400786b11ab60bb422d80030d46012c0248cfd00b60a543a283ab19d606cc64d404b9a62003c3588d5b05da03d400186a30dea012c64d805500ba0ae4055831311861e6c65b8735258d017602a806d247a06d2025c7190e2e024443f84848067116c37a804b1ac234cc0198477193a017407582b905920e6467f405d9a6609d4142824f19fd00ce69980f50dea1c5c38c8a8f0006003c51386b91abe00cc2b4851b0a5a333c02e84831aba015c24583f90062018c68b827f25460a9c6a181c711e204046764063860618840e7405d8dea15a428d82d11abd00ce00787170d7234cc37a8719151e000c2ee8ced006635741e78a911b4639f40858c9d19722c3c47881a3050a074a019c0030bba33b42e38d5f001e1c5c35c8d3301ea1bd48228719151e116c03186a30862122c79883970fc61f843ef83c51f7e1f2c15d8435086e350c2b5864d11e207ac01980a10326146c2968cdd039a333a025c6f50e2e1c6454780630006003c210805d00ee13242ee8977010a0e5c6b58031078a124c02580a71a05012e0188cef1a6e000c00786a302aa46cc13a804b047e23c46a340a799de34dc98e845b00c6000c00786a3050a0bcc11f87310e72351c3db872711e20c1421b806b0096193415b8d2a810b33bc69b80030dea0f3c5488da31cfa328c0858cbb1a0623c40d182791a8d01de37a842100ba116c00185690a5a01dc69b8cd1010a35ac1e78a911cfa328c1168d02810b108469b800f0e2e1ae4513851b0dea1c6454780030862124c241805707f200c40538621010a346c0e182a6814f34dc98e851b0db6192407682751a363ebc95182a71a8e071c3c688f1041e33ba042c0030962003c00b85c080ef000c251800f0db6005c6fb85c080bb000c00787190daa1b646b884a3099211ac11d8545002e3c5a01cc60f1899006e0cd84292645004e14280db0c4e342a001c00300ba004c00786a30e2e07ec982801b00ee0eac7c7802d0786081459b81650d6e021432180a70072025c6bf8d3905da016a053c6f5196e32f478f840d180502160fd86f5040e257c50f80a7197901de37a9111001e004c02e8003003601dc1f9808502ca057405dcd53196e00fe2a7803e810b34c46aa87190dea33ac0e583b7010a32dc0b085e70272354a042c52f03f6000437a8039201a06540424077801e004c02e800300361c6437a86d9099204e403b8d3b1a6234e40b0904508d611dc0b285690afe34d40e081510322064c2b68cd880ef1bd4009800f099204e4266805d0006006c0fd80770176044c0b08d531af633c423b8a4703960edc65281951f6d02ee009805d000607ec007801b099a132437a813900ee4c140bd856902a22c9c05d80391b1a11dc65b40bb85ca14bc10584cd0dea44440fd86a30e321b5c13e805b19d632b41d683b308ee33a452281c1043a02ea03bc0f508b605940ed815d1aa632f410b847700724b1c0ca90a91949006e195803d260a)))) (q (q (ReplayFast.packedGroup 6 0xdc69e4039802a004400186f51a1e33fc6858037051e1d244bb8cf7163a00e201ac011000635346ab8037003a3e3c368828f0c86345409e860f1ab5007600a80030dea025c09c91fd196d006e000801500221bd438b83f314ca0b8c0458f8f12ee2cac0988e00802b000c00a816700221c5c00d86b700061ae400a815f20ae34e46838cbd00020cc40b18cf107860edc29781751569006e00a8003007a00dc007816302ce0f0c1958d52802b00546be801b002a334c69c80111afe00ec00186db0c9600dc322828f0102003c2568d1d1aa60cf4195832f037e1a946b8401b802200546bf8d3905da334c00187170d461adc35c8187020e341c00e8275051e347497680791fd61e6c7ee8ca514ca354c19583ab106e051a00ac03b0022000c38b8035002a1adc00d80110e2e000c38c86f51b0a335469e8d751aca0bb424880650d4a03f420c8d5707e605bc22d816d19e608dc0e3810f054628f4154401b820e176c7934015806a00ec00880030e321b6c37a8717006e1a8c35c8187020e176c0b6910b003a15a40b78275051e01e41e186431f5e01041fc801508de070400d832b19f9005637a83f9006e000c38b8719151e00440c386d70cca011442e8014808b004438b8719090a1ae42518003020e3f6c0568045031a0352022c1eb0a6a1dd2020c00300221c5c35c84b300e61b5c36c8b2b189a01041ef83e1085e1f1440b92670a5d01060088957005e00c438c86db0e2e11bc22182e30382049201bc011006d00d601d801100061c6436a86db0dea1c5c02a887922c24bf429584ad0bba176c23e90730d7200c40158f8f009200d4033835516562bdc6a88d5b0d4a094201ac03b0022000c36a863b051600d42b98044806b3e3c38b871908fa004436b866500061b6c37a807b010205341318af701ce353c2d88034807700ec01ec003008205bc6be403b800600ec0839057003a0a3c008804b007a33e46878d07198a342467b8caf05da05bc19e81d5093a011c671404b800605a4020403d800600ec0839057003a01e41478275007a2994020816f19a635ec6a98cbd1a3a0cf40ea832b07563ee2023c0f9058500f601d8003020e415c00e803d0c8a1a8c147827500221c6437a804702de0f0c0e0801b07e6406c4bb92b70ad1006e024801b0656326a024c32b1a61006e008801b05da29d4690401b8e8a116c03a801a808f00ec001810720ae007401e86450d4609d40088d7f1a72334c6bd8ca505da127403281d50a790076001857300fa280c00e80458e2e0b8c00081fb040e1b440d789fb144606e412e888a807b000c01d80110dae1b5414786430c821284197814e8077004400187170d7200ec01e851b02de05b41e1804504be094201dc03b00221c5c35c86d50e321b5c36d86d91afe34e42a185e51af635c46b086a502363cf454a403b807635f41ff92b7007b000c38c86f50fba15a201dc3ff00221c5c35c803780061b54325828f04cd004600880339f1e053a016c02d0005006e00186f522220cac1f990cd1936006c675802d82de05a405d401b9a62000c36880790dea0edc603899b196e06644618cda802f1bd438b82cd236e1d041a440118022000c0b78040802700046988ceb199a35041db82fc8023000c36a86f50db2004c03d8011180604e41de83c3260a23c481e40118006004c03d8017041614bc9828010802f000c009807b0dea19f400b808900220344297911100362a34038401180060ef459b83c311e205a40b180111af632f466984af008a148c6b0401b8006004c03c86f50656034429791111aa640941f983f913e2094405584771ac21cec5138cbd0cb601142018c4c802f000c009807b0e2e329400d801705c5006e69c80010006006c68382c91482380419883c302d232f200dc003002f3f346be401383f6000c37a87170ae6243410382e3143e0c1a007c0030dea4c42001c003001e1a8c00980170852006c2568033007600dc0f4853920ea41dc2079001013a190c018802f003e3454125822f02b609fc67e89ed14460cdc11e8182803700b40098017084610a4215800f003613246af403b805a004c00b854b0006003c01985df02f100ce38b803a805b004c00b84230a96000c00786d50dea1c5c36c8c03005a1514019803b944e1ae40648d248067004c00b854b0006108c01681770026005c36a854b0dea300c36c8003084600b42a2803709462c7400781fb027205e450f82050e761e4a016c0970dea300c29c802d1971005e009800f0dea00cc00b8c650076132404b8c63005b00b409c403b802e319400980030dea0fcc63a841b15ee31dc29c822e802f005c019c013001e1c5c51386b918f6107c2128c77019231d200bc13f0026152c0bc800100061c6437a87170bbe086c601813914b62a3c54d83bd067a03a2009c003001e1bd40098c7d009231dc00b8c7508320f1c6408c7b0946176c35885690a5a3e6c63281fb06560f0c1de816b11ee00ec631830118de011c0878c6d05b20c2a00bc01318fa000c37a9045002e31940f4852d0349005e37a83f3002631f40248c7700d231c40078717006600f4025805b08ee015c54886b918f60fe4066805d002e0ba41738c6d04ca31ba00bcc6b18f2122c13a8c710006003c35186d70e2e018c00b8c6f0cd601ac1228727057a31ca00bc031000612c422d800f0d46) (ReplayFast.packedGroup 6 0x32024c11b04b6082409f8149023a12a406a4039820604d40a4402380e200f404380d30112020400986ef0e2200e403585f3086601240458e0500fa019c18d80231eea01ec00284e1107243ac3eb88190fd60ccc485402382b2021408580228093021c219801300ce1c4404386ef070e012441c87f9000a3bcc7ba8084807301c401c82af070203f40a740718072061403882af01ce027c8094071824e05f401e80870102004c03580711eea023a038c08700f6001405b403982c6029408d81270212004c22d80350112034c01c806b01ea0334082843100e20012052c13900d600d401cc013007a021c33981090be203a404480d3007220fc40b8605165a001201cc2af007219cc353867d014a23aa09cc13902c700f40434139886600d4066408f811e0212066c64d002604242f8808901a603d482540838106033209ac13502722512069c089097a0202062c0e301a603640624161847a01a2098c067025601da05dc131154501d608a805a80e3019409f406d80ea01c4036893d0175056e03281150a25056604085a10109054e08a8016828f005409e8146829b203c08440b789c202da0a5c56b0b8105262c08280828f160c140413f8b0a0a0209ec447050104ee2278280827316dc14041358b720a02098c5ad0501049e0c58280824b13cc140411b8b1e0a0208ac58b0501044e2c48280820713b414040fd91c604ea00cc5fd003103e6015811281cf238c13040db8e0a052a061c59701850236046813481ab06c41e040cf89a204046bb40af8f3e0cd4051c23d0025020e1ad80da809f14446de8516808b034411e80d480730ca44494035829e00b67c78fb5006a013c01280130cee00b407e83f3002e167404186b90d7a00e433e86490ad21a2430e84ed00d62bfc0224083804a00b407e80130cee020c03585f3014637c40678c0f0cfa0a7c0818653102618aa051c3bd0d6200d4324802d004a19dc00b859d1ee2302c5e1846d073647b41bc85870dbe13cc1384083805a19dc01a801716ae192431e89350bc100b601a8083004a19dc057801f02aa0a947ea847b0059013e33b804f0455020e01a91cf0cee005c041847901461ae435e86490d221a3c1cf80e6810719dc00b858d006a0b7c315815501061ae435e847f04ee39ba041c67705be133426283bd12460f0a01cc6b90d7a020c0884035804a004c8e78677077a3ed41e1931516ae1bb40f681dd0212000401a86b90cfa260c0db806b03ea43d4016880b10460f543098039171a0fa420c8be50836175a01cc275075619dc35182b9053e087c17791bb05be0a84148847b1fc6362c3cc8310806b00d400086ed02120ef41e181dd262a3ed401291cf0cee10ec00b818f08da039c59384a102b203f41f9859d1dea0b4c60185691d7a3a7c3078ecc806b4c547da83bd239e19dc478896b03ca063c00b402580023e3c0d08677077a046c01286b90d7a192430f802d25c2090c2cb811f01f204542858230804b3dc408d867703423ed41de8039005a090c0d5806b004a0e748e784d3178641ac6078c0b094a1924155811f032e08c401a86df0dc6060201ac7bb121e00d208fc4e50ac643ba01cc11b239e00e208dcfb50dda042408d896b096628fc0ac82af03420a04009806b126e021a08dc3c303fe083c7da8013239e19f40db806b0356056414f808707ce2e32089c03117f903de1c38066811f01ac1f380f70502139c0c5808e8027004c622410f80262ce2086c01304d1042e00982488197004c065409b8026026a084c0131899041e0098e388043004c010400d80260032080c013186503f60098af681f3004c6d840f580260dca076c0130e5d03ae00988ac81d3004c4a940db80262cba06ac01314cd03460098ac8819b004c5b440bb8026257a056c013136902ae00989c4814f004c4b740a1802628aa04ec01314d9025e0098a88812b004c53c40918026298a045c013176502260098c52810f004c5eb40858026305a040c013186d01f60098b5c80f7004c5fc40778026271a03ac013142501ce0098a7080e3004c4e9406d802627b2035c01318a101a60098a8a80cf004c58c406589ce0a02027c573009e4042031c2cf0501004e000801280bb165c80187bc80b715fc14040559fc2053a025c675002d012637991a4808f158c8574039835200e200dc01b222500d627485f90069000e00183a0808b000c12a404180063db201fc0030c0100f600182f08077000c79540398006451a01bc0030c2d00d600192fe805b000c943401d8006468a00dc00307a1005e001871c802b16341404013829e004c2af887c8027157c583401180060862007c3eb182a13fa001c0150022000c37a8717001e1ae400b801300a2406c01b8d65083e35d200bc00f002a152c0018719084a0cac1e187e502d2025c65d401380221c5c00786b91aa2356c698801d0d4a3e3c128400f800200542a580030dea041c00d800f094200d409c8049065644442ae803f0a9e00b400b8cb703ce33ac0af8455076e333400980e716520cf41808d14806b006c2508003020e4c144a0401b802a152c00186d50dea1b6400d8035065623d41e1401b8006041c00a80110dae1b5437a871700a20fcc1fc895700360a2c79186390d6e2a7c6268bf31b09006e53280031e361bd41f98051020e0054008871705c600e400d808b12ee)) (q (ReplayFast.packedGroup 6 0xf9c0224043805a3e3c8a0826c806b100c065403380ca01d200ac0e11ef5003e0338015071e001400740158066020437980470e2a1e9400a8001004e003c01f803501d2004200ac6f3008e21943f5803f006a367403d4011866a08d4008400f808e0054019803f0de6195404a800f226a010a023c01500d201ec387806b0d961b243888713006600fc47d8081006a004411a83350f461fbc7e04015814601ec01f80770572003c1c680330de604ac00a80b3080a1fbc3cf800117820cd418d810e802b00cc36583350f461fbc040803f0029010e01f809d013645540394029827a19c40a3813f0dc620ea00ec84b1022048c00e884b0fb6048c032811502b6145c2a583e10202482c23181a3086202b408c805a803b12f448d80dd0039001600280768023053c1cf814f1f1e22ac0088066802b021403d803522a900460a786f3000a01dc1c78011002a004a00ec065022a259200ac00500ee01ac076812f103617cc0fd80a103fa18141f083e707d2021c03d8679002a414402f8aeb00ca0174027806f01fe1262008c02d011201ac915883f010203d4024829f20a208a4043400f807e007401480110026000403380090086020c03e831b06b61954048834b16f608f400740439f1e00a60008067001201f418d80290026021c03d865502c200d4007c3eb066a47cc3d187ef001d00e6074878a8053002400e804b002a00d432a871100f62814239401d811200040a78069003a00e40148066803b00e4388801d00d20204387806b0d921c4432a800900f601dc50284bf09fa0c7c3f6859f0fb2018c04383e510b500e60048035826201ea014c02700ce1bcc32a80af10c9009e18d807c803b044c05d400d80d603b403f4009829e158c019800d1eea0024272802d003a009c09980290686011c268871b077a0f0c8e091fd262a077407d871f0222101c49040298012009c1f0812300ce3dd411a80130c16207c3d2803917cd009e0338f75001208d400980c71be61c6c1f0804100363d0a00ec563001213940aa801d028637ca00ec00902aa010c006802d0c96019c2b18f7500261264113822504461a0c8fe814507c2444c00e867900d6199c09081f8801b002411a801309ca01c42b180590e0a04242f88dbb0e2200a408a874c8013053c00684b30282002200ec01b22cd002600e800d020212cc2cb80090cf2055c7ba806700262b3c0638bfd01020f8402884bf00d608cc0554009829e007400684b300260504080802700462b3c1f088c7001203b2013cafd097e0712004c01d0ac6003425984e50202165c56780f90ce249e44ff802702ae1e2400480c2803b053c00684b302823dd40d58052801b003400984e5006a165c7ba806d00c2022c2b18acf13fe0f84013847708d611d48b3805700d6130c06b813717fa19ac1a387050039022e0d5803480db00d40068acf08ee11ac23a81ab1f1e015e2cb8e5517fa015c15582e080af165c72a8bfd159e0f84063801300e2459c0358789056a19aa01ac00d000200cc2688035029e0c24029c0350026022c01dc0710026459c035866f00823d0c01d827505ed010638881528077459c035880f00da1b04084400d801a165c01d804080a319e45b182ad0f120b84238866a808300340d5800d0b2e031c56783e1002601c48b3806b0ce2055c3c48bfd0ac6009c27289ff01f2002633880011256023419f882b001100360288f75001a37cc02381230e36045438880530caa0102029cf75029e0b8c98a80528083004c377884b0fb6023c1f384631d0e459c02b8041086204a403592f921a5023e022818901a1010674380570c860bda006cf75001a00e6033801b871e01da006c14f02820f84028801322ce01ac006801b0c8a00d402b401b811e047a006c3e10026459c03583ab0ac61bbc272859f001a1c447a18827101e1b34084889105961c1404784310a8a18f40a888ab0c9604a40a5804504ea44f48e88489241603bc164811705da03ac0bf8288801b158c08a80c70072266400680410a76057400d83770775023e12b80c9018e1c6c08a854721a5015e0098109101e34140b080668083158c272811513fe00e406d8645008203ca028c4e51d1a014408a8563018e011c76f825707c23b4c2118db902be0d4c00981090be235dc413832d00cd014602b85470ac63b4c76f87c908460f3c1fb80511b71015e76d80870ac63b7c7ba8057005e3a3400983e708663b1c03583cd1da6108c6dc90cd01723dd42b18edf1da6108c6dc90cd1c3235dc00984e50caa043411e80a7011e38ec0af83530299015e2b180390026015c763808b87ce021a02bcf751dbe27bc287920107ee38ec02880571b7238642118ed3011e02b404581730a720932045c08b1cbe15b477084ad03be052a047c1a3033a39c472f808b83b2494a036c10700d901c601f865480531b2c034802900cd015626e8d9f00c90126084806b01ea039201fcfb5029d00f611e8066807313944ff86ae8047025425f8096801b049409d813e800b015401a803d010e020400986ef011201c4011811b001a022c01f80ed0072040c7ba813f000a10c407b88388073008c08d800d007e03b400b808b00e200f40438081010a00e409f8149095202fc4eb838105ae06f201cc01309ba019403d854d01ee069a006c023023601c401e80e904b6082401c804900ca) (q (ReplayFast.packedGroup 5 0x1c0008a3f001d0006033803f0036001400380030bee02f4218800f00ce1bcc0048085001a001c03380010016003c00486f3000a22ac47d80030bee02f4481808900fa0c6c0408431010a0154043811502760044026892b006e033a002c00700ce0004005806b01da004c003800500cd004e379885f0ff2003c00480e9010a02040448087004e00440ac91d8802300fc37987150f4a003c00e8010800f00fc32a800b0006003c0048013002a02040338085011201a411e8553097e03c481f806b1016001c2e8815900310056009803f0016019c043806901a601dc11e809307ce43a2005c00b0356003a006c1590181002e06f80030d82003c01280710026002c04383e7007a0032005c00f004a01a2001c00f001600940348013000601ac38781090132019a005cf8f00061a5c07a8015001500161c78004802b3e3c00180f5007e01ac387810900261efc00a80670cf220b40978004802b1c3c32a90bd02520b0401191d08017134408086451dc5000e001800f0012104c00586710cde3e3c32284d10202005a005c00f001606ac00a40198b2e0024032813d0476006200ac001001e002c7c780090006104c322800f001200540ac81bb003d0056007859700120194014813d00fa00648b1823b1076005425885ff0cd209cc1bc81d0803f008476b4019827a00ca005c00f0012002c00c8001050d0066005810109a2003c00480030826191400bc0211da5002e007800b0b22005a005c0df001e000c004801f003200ac06c86630dc617fc3c491f5002e1eec0058079046100ae97a80390d71007e007893508a2054a00cc54b001e00943df8b2d0caa0104004801901c600bc2e186b9006612cc0ac8f810101006600c86e507860d0435c868d07860ef498a81ff1231006649486630f161992001c00f001213a42fe802d0006159c00c802b07be04b400f8016805f003c00484a50d1612c4080864500660564770401f801e000c01685fd0ace002400c802b09d20f7c00f81090cde19cc12081010c8a02c470c8ed3168e00d2015c00f0012457c20a929f006603140ac866f0089000e01685fd001e13a4004800307be144420a871b0189000e7c78001001e004c1f084e922a600b42fe801f005e00ac018810900121c2c00180bd24ce206c01d8115027e00cc1bd823b096236ca01dc6550f7e1c44423402d801e13a41e7884100760024222813b03760564021802d008b04040544043879e003c27489a1108200ec0048445027606ec0ac844b23ca007c0158109016a010c0808ed1006a385a021c66f0f161ae201dc04302761c442228109001e13443378b2d0caa004c2f8803b1b76) (ReplayFast.packedGroup 0 0x14f1f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35927 : (runProg 6 (evenMask 217) (s35927,get4 s35927 0) p35927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h88 h90 h93 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35927 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z5117,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1771 36),Z5798,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2556 u114 114),Z6977,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4111,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z978 28),(R Z5305 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1973,(R Z6022 u52 52),Z1973,Z1973⟩,⟨Z2848,(R Z7516 u88 88),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R Z4463 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5404 u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u46 46),Z6378,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5620,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z6702 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z5177 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),(R (R Z5834 u63 63) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2646,(R Z7036 u52 52),Z2646,Z2646⟩⟩,⟨⟨Z288,Z4215,Z288,Z288⟩,⟨(R Z1044 u29 29),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2010 71),Z6079,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2877 u127 127),(R Z7628 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z436,Z4594,Z436,Z436⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5435,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2198,Z6446,Z2198,Z2198⟩,Z3319⟩,⟨⟨Z660,(R Z5010 u124 124),Z660,Z660⟩,⟨Z1584,(R (R Z5641 u114 114) u124 124),Z1584,Z1584⟩,⟨Z2402,(R (R Z6837 u52 52) u88 88),Z2402,Z2402⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R (R Z5206 u90 90) u124 124),Z887,Z887⟩,⟨Z1900,(R (R Z5860 u114 114) u124 124),Z1900,Z1900⟩,⟨Z2665,(R Z7172 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),(R Z4280 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1081,(R (R Z5367 u90 90) u114 114),Z1081,Z1081⟩,⟨Z2054,(R Z6162 u52 52),Z2054,Z2054⟩,⟨(R u57 Z2938 57),(R Z7801 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4690 u63 63) u114 114) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z5484,Z1378,Z1378⟩,⟨Z2237,Z6570,Z2237,Z2237⟩,Z3378⟩,⟨⟨(R Z704 u94 94),(R Z5052 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5732 u114 114),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R Z2451 u127 127),Z6886,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z948,Z5244,Z948,Z948⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨Z2761,Z7405,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4354,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R Z5385 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),Z6278,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7846 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4921 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1399 28),Z5599,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2269,Z6638,Z2269,Z2269⟩,Z3446⟩,⟨⟨(R u71 Z742 71),(R Z5080 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5768 u114 114),Z1712,Z1712⟩,⟨Z2495,Z6924,Z2495,Z2495⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,Z5122,Z798,Z798⟩,⟨Z1803,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1803,Z1803⟩,⟨(R Z2585 u54 54),(R Z6986 u88 88),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),(R Z5310 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨Z2852,(R Z7550 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),Z4539,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z5409 u90 90),Z1193,Z1193⟩,⟨Z2169,Z6390,Z2169,Z2169⟩,(R u121 Z3060 121)⟩,⟨⟨(R u93 Z631 93),(R Z4964 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 Z1515 62),(R (R Z5624 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z6717,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z5191 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2651,Z7079,Z2651,Z2651⟩⟩,⟨⟨Z292,Z4239,Z292,Z292⟩,⟨Z1053,(R Z5344 u90 90),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z6094 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7675,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z458,(R Z4614 u124 124),Z458,Z458⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5441 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2217,Z6471,Z2217,Z2217⟩,Z3328⟩,⟨⟨(R Z675 u46 46),(R Z5019 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1604 u127 127),(R (R Z5646 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2426 u63 63),Z6860,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u114 114),Z5215,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1908,(R (R Z5865 u63 63) u127 127),Z1908,Z1908⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z7263 u52 52),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4291 u90 90) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5371 u90 90) u124 124),Z1088,Z1088⟩,⟨Z2070,(R Z6190 u88 88),Z2070,Z2070⟩,⟨(R u57 Z2943 57),Z7812,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z519,(R Z4714 u124 124),Z519,Z519⟩,⟨Z1385,(R Z5492 u124 124),Z1385,Z1385⟩,⟨Z2241,Z6586,Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R Z5057 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R Z6890 u88 88),Z2459,Z2459⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R (R Z5267 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),Z5970,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7454,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4428,Z334,Z334⟩,⟨(R u7 Z1135 7),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6314,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7852 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z583 76),Z4927,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1407 28),(R Z5606 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6650,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3455⟩,⟨⟨(R u71 Z749 71),(R Z5084 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1726 36),(R (R Z5777 u114 114) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2504 u128 128),Z6934,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),Z5138,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1814 u100 100),(R Z5812 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2634 u52 52),Z7022,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨Z1012,(R Z5317 u90 90),Z1012,Z1012⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R Z7562 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1204,(R (R Z5413 u90 90) u124 124),Z1204,Z1204⟩,⟨Z2183,(R Z6406 u88 88),Z2183,Z2183⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u93 Z644 93),Z4982,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u62 Z1520 62),(R (R Z5631 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z6800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5849 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2657,Z7112,Z2657,Z2657⟩⟩,⟨⟨Z296,(R Z4255 u90 90),Z296,Z296⟩,⟨(R u93 Z1060 93),(R Z5348 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2023 71),Z6118,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2910,(R Z7705 u88 88),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4647 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1302 28),(R (R Z5463 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,(R Z6502 u88 88),Z2224,Z2224⟩,Z3351⟩,⟨⟨Z679,(R (R Z5028 u63 63) u127 127),Z679,Z679⟩,⟨Z1614,(R (R Z5651 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2431,Z6866,Z2431,Z2431⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨Z1919,(R (R (R Z5871 u63 63) u124 124) u127 127),Z1919,Z1919⟩,⟨(R Z2740 u54 54),Z7326,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4308 u90 90) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u54 54),(R (R Z5376 u90 90) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2077 u100 100),Z6214,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2947 57),Z7824,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4731 u63 63) u124 124) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1389 u92 92),(R (R Z5497 u114 114) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z6610,Z2245,Z2245⟩,Z3422⟩,⟨⟨(R u7 Z720 7),Z5065,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5748 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6895,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z968,(R Z5283 u124 124),Z968,Z968⟩,⟨Z1957,(R Z5986 u88 88),Z1957,Z1957⟩,⟨(R u126 Z2806 126),(R Z7481 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4443,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6334,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4936 u63 63) u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5611 u114 114),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2318 u46 46),Z6674,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3471⟩,⟨⟨Z774,Z5089,Z774,Z774⟩,⟨Z1756,(R Z5784 u124 124),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6952,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z5151 u114 114),Z811,Z811⟩,⟨(R u36 Z1819 36),(R (R Z5822 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2642,(R Z7029 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z270,(R Z4192 u90 90),Z270,Z270⟩,⟨(R Z1020 u92 92),(R (R Z5321 u90 90) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1995 7),Z6066,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2873 u127 127),(R (R Z7586 u52 52) u88 88),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4575,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),Z1235,Z1235⟩,⟨Z2188,Z6426,Z2188,Z2188⟩,(R u126 Z3205 126)⟩,⟨⟨Z654,Z4987,Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z5636 u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2393 126),(R Z6831 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R (R Z5202 u90 90) u114 114),Z877,Z877⟩,⟨Z1896,(R (R Z5855 u114 114) u124 124),Z1896,Z1896⟩,⟨Z2661,Z7164,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),(R Z4272 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5363 u90 90),Z1076,Z1076⟩,⟨(R u36 Z2041 36),Z6142,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2928 u88 88) u128 128),(R (R Z7732 u52 52) u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4679 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1346 28),(R Z5471 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,(R Z6518 u88 88),Z2233,Z2233⟩,Z3357⟩,⟨⟨(R Z699 u94 94),(R Z5042 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1630 u64 64),(R (R Z5716 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2440,(R Z6876 u52 52),Z2440,Z2440⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,Z5240,Z942,Z942⟩,⟨Z1923,Z5895,Z1923,Z1923⟩,⟨Z2746,Z7338,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R (R Z5380 u90 90) u124 124),Z1121,Z1121⟩,⟨(R Z2081 u100 100),(R Z6250 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7832 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z538,Z4908,Z538,Z538⟩,⟨Z1393,(R (R Z5505 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u36 Z2253 36),(R Z6623 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3428⟩,⟨⟨(R u71 Z733 71),(R Z5075 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5754,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,(R Z6899 u52 52),Z2482,Z2482⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4083,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z972 28),(R Z5296 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z7495,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4448 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5400 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z6358 u88 88),Z2151,Z2151⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4946 u90 90) u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u93 Z1487 93),(R Z5615 u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,Z6686,Z2334,Z2334⟩,Z3498⟩,⟨⟨(R Z784 u12 12),(R Z5096 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5788 u63 63) u124 124) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2547 121),Z6965,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z5118,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1773 36),(R Z5800 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2570,Z6978,Z2570,Z2570⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4114 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5306 u63 63) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1974,Z6026,Z1974,Z1974⟩,⟨(R Z2849 u63 63),(R Z7518 u88 88),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4466 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5405 u90 90) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2163,Z6382,Z2163,Z2163⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z625 u29 29),Z4955,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5621,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6706,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z5181 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1827 36),(R (R Z5836 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2647,Z7060,Z2647,Z2647⟩⟩,⟨⟨Z289,Z4223,Z289,Z289⟩,⟨Z1046,(R Z5341 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6082,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,(R Z7639 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4599 u114 114),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5437 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z6450 u88 88),Z2207,Z2207⟩,Z3322⟩,⟨⟨Z663,(R (R Z5011 u63 63) u127 127),Z663,Z663⟩,⟨Z1585,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1585,Z1585⟩,⟨Z2403,Z6856,Z2403,Z2403⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z891,(R (R (R Z5207 u63 63) u90 90) u127 127),Z891,Z891⟩,⟨Z1902,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1902,Z1902⟩,⟨Z2699,Z7207,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z314 7),(R Z4286 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5368 u90 90),Z1082,Z1082⟩,⟨Z2058,Z6166,Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7808,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4691 u63 63) u114 114) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,(R Z5486 u124 124),Z1379,Z1379⟩,⟨Z2238,Z6574,Z2238,Z2238⟩,Z3382⟩,⟨⟨Z705,(R (R Z5053 u63 63) u127 127),Z705,Z705⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5736 u124 124),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),Z6887,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,(R Z5245 u124 124),Z950,Z950⟩,⟨(R (R Z1945 u46 46) u54 54),Z5958,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,Z7417,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4362 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5386 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7848 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4922,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1401 28),Z5600,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2272 76),Z6642,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),(R Z5081 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z5772 u124 124),Z1720,Z1720⟩,⟨Z2498,Z6925,Z2498,Z2498⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,Z5123,Z799,Z799⟩,⟨Z1805,Z5807,Z1805,Z1805⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6988 u88 88),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4123,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z999,(R (R (R Z5312 u63 63) u124 124) u127 127),Z999,Z999⟩,⟨(R u7 Z1981 7),Z6034,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,Z7553,Z2854,Z2854⟩⟩,⟨⟨(R Z386 u88 88),(R Z4548 u124 124),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1195,(R (R Z5410 u90 90) u124 124),Z1195,Z1195⟩,⟨Z2173,(R Z6394 u52 52),Z2173,Z2173⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u93 Z635 93),(R (R Z4965 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 Z1516 62),Z5627,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),Z6719,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5192 u63 63) u124 124) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),(R Z5845 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2652,Z7089,Z2652,Z2652⟩⟩,⟨⟨Z293,Z4243,Z293,Z293⟩,⟨(R u93 Z1054 93),(R Z5345 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),Z6098,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7683 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4619 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1290 28),(R (R Z5442 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2220,Z6474,Z2220,Z2220⟩,Z3331⟩,⟨⟨(R Z676 u46 46),(R (R Z5020 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1606,(R Z5648 u124 124),Z1606,Z1606⟩,⟨(R Z2427 u63 63),(R Z6861 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5216 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1909,(R Z5866 u124 124),Z1909,Z1909⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z7292 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4298 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1093,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1093,Z1093⟩,⟨Z2071,Z6198,Z2071,Z2071⟩,⟨(R u57 Z2944 57),(R Z7813 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4718 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,(R (R Z5493 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2242,(R Z6594 u52 52),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u7 Z714 7),Z5060,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,(R Z5271 u114 114),Z964,Z964⟩,⟨Z1951,Z5974,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z7463,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4432,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5391 u90 90) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6318,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2965⟩,⟨⟨(R u76 Z585 76),(R Z4931 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1409 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,Z3456⟩,⟨⟨(R u71 Z751 71),(R Z5085 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1729,Z1729⟩,⟨(R Z2505 u128 128),Z6938,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z803 76),(R Z5146 u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1815 u100 100),(R (R Z5813 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2635 u52 52),(R Z7025 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z267,(R (R Z4187 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5318 u90 90),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u7 Z1990 7),Z6047,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2863,Z7563,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1205,Z1205⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,(R u62 Z3183 62)⟩,⟨⟨Z647,Z4984,Z647,Z647⟩,⟨Z1553,(R Z5632 u114 114),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6812,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5199 u90 90),Z859,Z859⟩,⟨Z1879,(R Z5850 u124 124),Z1879,Z1879⟩,⟨Z2658,Z7148,Z2658,Z2658⟩⟩,⟨⟨Z297,(R Z4261 u90 90),Z297,Z297⟩,⟨(R u93 Z1064 93),(R Z5349 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2030,(R Z6126 u88 88),Z2030,Z2030⟩,⟨Z2916,(R Z7707 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z470 76),(R Z4651 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1305,Z5466,Z1305,Z1305⟩,⟨Z2226,(R Z6506 u88 88),Z2226,Z2226⟩,Z3352⟩,⟨⟨Z680,(R (R Z5035 u63 63) u127 127),Z680,Z680⟩,⟨(R u28 Z1617 28),(R (R (R Z5652 u63 63) u124 124) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2432,(R Z6867 u52 52),Z2432,Z2432⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z5237,Z938,Z938⟩,⟨Z1920,(R (R (R Z5872 u63 63) u124 124) u127 127),Z1920,Z1920⟩,⟨(R Z2741 u54 54),Z7335,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u54 54),(R Z5377 u90 90),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2078 u100 100),Z6218,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2948 57),(R Z7825 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1390 u92 92),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2247 36),Z6614,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3424⟩,⟨⟨(R u7 Z722 7),(R Z5071 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5749 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6896,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨Z969,(R (R Z5284 u63 63) u127 127),Z969,Z969⟩,⟨Z1959,Z5994,Z1959,Z1959⟩,⟨(R u126 Z2807 126),(R Z7484 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4444,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z5397 u90 90) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6342 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u76 Z594 76),(R Z4939 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5612,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2319 u46 46),Z6678,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3472⟩,⟨⟨(R Z779 u12 12),Z5092,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5785 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2512 57),Z6953,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5155 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1820 36),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2643,Z7031,Z2643,Z2643⟩⟩,⟨⟨Z284,Z4203,Z284,Z284⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5322 u90 90),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,Z7599,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R Z4582 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,(R u126 Z3207 126)⟩,⟨⟨Z655,(R Z4989 u124 124),Z655,Z655⟩,⟨(R u93 Z1580 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2394 126),(R Z6832 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z5203 u90 90),Z879,Z879⟩,⟨Z1897,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1897,Z1897⟩,⟨Z2662,(R Z7165 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),(R Z4274 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5364 u90 90),Z1077,Z1077⟩,⟨(R u36 Z2042 36),Z6150,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2929 u88 88) u128 128),Z7798,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z484,(R Z4683 u114 114),Z484,Z484⟩,⟨(R u28 Z1347 28),(R (R Z5472 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2234,(R Z6522 u88 88),Z2234,Z2234⟩,Z3372⟩,⟨⟨(R Z701 u94 94),(R (R Z5045 u114 114) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5723 u124 124),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R Z2448 u127 127),(R Z6879 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5241 u114 114),Z943,Z943⟩,⟨Z1924,Z5899,Z1924,Z1924⟩,⟨Z2755,Z7377,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),Z4319,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2082 u100 100),Z6262,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2953 121),(R Z7835 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z545,Z4912,Z545,Z545⟩,⟨(R u28 Z1395 28),(R Z5506 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2254,Z6626,Z2254,Z2254⟩,Z3430⟩,⟨⟨(R u71 Z736 71),(R Z5077 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5759 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6900,Z2485,Z2485⟩,Z3677⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4086,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z973,(R (R Z5297 u63 63) u127 127),Z973,Z973⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R Z2821 u114 114),Z7498,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z343 7),Z4454,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5401 u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u46 46),Z6366,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4947 u90 90),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u93 Z1490 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2336,Z6690,Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u76 Z785 76),(R Z5100 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1763 u114 114),(R Z5794 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2548 121),Z6974,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z5120,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1791,(R (R Z5801 u63 63) u127 127),Z1791,Z1791⟩,⟨(R (R Z2581 u52 52) u54 54),Z6979,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4116 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R Z5308 u124 124),Z982,Z982⟩,⟨Z1975,Z6029,Z1975,Z1975⟩,⟨(R Z2850 u63 63),Z7533,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4467 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6383,Z2164,Z2164⟩,(R u121 Z3058 121)⟩,⟨⟨(R u93 Z628 93),Z4956,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5622,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2346 u125 125),(R Z6710 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5188 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2648,Z7074,Z2648,Z2648⟩⟩,⟨⟨Z290,Z4227,Z290,Z290⟩,⟨(R Z1049 u29 29),(R Z5342 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2013 71),Z6086,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7661,Z2888,Z2888⟩⟩,⟨⟨Z450,Z4606,Z450,Z450⟩,⟨(R u121 Z1277 121),Z5438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,Z3323⟩,⟨⟨Z666,(R Z5015 u114 114),Z666,Z666⟩,⟨(R u93 Z1590 93),Z5643,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2405,Z6858,Z2405,Z2405⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z5211,Z902,Z902⟩,⟨Z1903,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),Z1903,Z1903⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7212,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4288 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1084,(R Z5369 u90 90),Z1084,Z1084⟩,⟨Z2059,Z6178,Z2059,Z2059⟩,⟨(R u57 Z2940 57),Z7809,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4707 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1381,(R (R Z5487 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u7 Z707 7),(R Z5054 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5737 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2453 u127 127),Z6888,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R (R Z5246 u63 63) u127 127),Z952,Z952⟩,⟨(R (R Z1948 u46 46) u54 54),Z5962,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7428,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4366 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5387 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6298,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),(R Z7849 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4924,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1403 28),(R Z5602 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u76 Z2275 76),(R Z6646 u52 52),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3452⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u90 90) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1723 36),(R (R Z5773 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2501 u128 128),Z6926,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,(R Z5125 u124 124),Z800,Z800⟩,⟨Z1808,(R Z5809 u124 124),Z1808,Z1808⟩,⟨Z2613,Z7003,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4139,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1000,(R Z5314 u90 90),Z1000,Z1000⟩,⟨(R u7 Z1984 7),Z6039,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,(R Z7559 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨Z1197,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1197,Z1197⟩,⟨Z2175,(R Z6395 u52 52),Z2175,Z2175⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u93 Z637 93),Z4980,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u62 Z1518 62),Z5628,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2382 126),Z6725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5195 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5846 u63 63) u127 127),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2655,Z7101,Z2655,Z2655⟩⟩,⟨⟨Z294,(R Z4245 u124 124),Z294,Z294⟩,⟨Z1056,(R (R Z5346 u90 90) u114 114),Z1056,Z1056⟩,⟨(R u71 Z2021 71),Z6110,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2905,(R Z7687 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z460,(R Z4627 u114 114),Z460,Z460⟩,⟨(R u28 Z1299 28),(R Z5458 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,Z6478,Z2222,Z2222⟩,Z3335⟩,⟨⟨(R Z677 u46 46),Z5022,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1611 28),(R (R Z5649 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2428,Z6864,Z2428,Z2428⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5220 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1911,(R (R (R Z5868 u63 63) u124 124) u127 127),Z1911,Z1911⟩,⟨Z2719,Z7299,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4306 u90 90) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u54 54),(R Z5373 u90 90),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2072,Z6202,Z2072,Z2072⟩,⟨(R u57 Z2945 57),Z7814,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4719 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1387,(R Z5495 u114 114),Z1387,Z1387⟩,⟨Z2243,Z6602,Z2243,Z2243⟩,Z3390⟩,⟨⟨(R u7 Z716 7),Z5063,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5745 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,(R Z5275 u124 124),Z966,Z966⟩,⟨Z1952,Z5978,Z1952,Z1952⟩,⟨(R Z2771 u125 125),Z7464,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4436,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5392 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6322,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u76 Z587 76),Z4933,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1412 28),Z5608,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2310,Z6658,Z2310,Z2310⟩,Z3458⟩,⟨⟨Z758,(R (R Z5086 u90 90) u124 124),Z758,Z758⟩,⟨Z1732,(R Z5781 u124 124),Z1732,Z1732⟩,⟨(R Z2506 u128 128),Z6940,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z5148,Z804,Z804⟩,⟨(R Z1816 u100 100),(R (R Z5815 u63 63) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2637 u52 52),Z7026,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z268,(R (R Z4188 u63 63) u127 127),Z268,Z268⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5319 u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u7 Z1992 7),Z6050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,(R Z7564 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R Z4567 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R (R Z5415 u90 90) u124 124),Z1206,Z1206⟩,⟨Z2186,Z6418,Z2186,Z2186⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z652,(R Z4985 u114 114),Z652,Z652⟩,⟨(R Z1574 u29 29),Z5634,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2390 126),(R Z6816 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3534⟩⟩,⟨⟨⟨Z35,Z3820,Z35,Z35⟩,⟨Z864,(R Z5200 u90 90),Z864,Z864⟩,⟨Z1893,(R (R Z5851 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2659,Z7149,Z2659,Z2659⟩⟩,⟨⟨Z298,(R Z4262 u90 90),Z298,Z298⟩,⟨(R u93 Z1067 93),(R (R Z5350 u90 90) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u36 Z2035 36),Z6134,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2925 u128 128),(R Z7713 u88 88),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4658,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1313,(R Z5467 u114 114),Z1313,Z1313⟩,⟨Z2230,(R Z6510 u88 88),Z2230,Z2230⟩,Z3353⟩,⟨⟨Z683,(R Z5040 u124 124),Z683,Z683⟩,⟨(R u28 Z1618 28),(R Z5711 u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2434,Z6874,Z2434,Z2434⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,Z5238,Z940,Z940⟩,⟨Z1921,Z5875,Z1921,Z1921⟩,⟨(R Z2743 u54 54),Z7336,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5378 u90 90),Z1108,Z1108⟩,⟨(R Z2079 u100 100),(R Z6226 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2949 121),(R Z7828 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z531,Z4904,Z531,Z531⟩,⟨(R Z1391 u92 92),(R Z5501 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z6618,Z2248,Z2248⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R (R Z5072 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5750 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6897,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4070,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z970,(R Z5290 u124 124),Z970,Z970⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨(R u126 Z2812 126),(R Z7486 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4446 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5398 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6346,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4941 u90 90),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u93 Z1484 93),Z5613,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2320 u46 46),(R Z6682 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3473⟩,⟨⟨(R Z780 u12 12),Z5093,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u100 100),(R Z5786 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z6954,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z5163 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),(R Z5830 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2644,(R Z7032 u52 52),Z2644,Z2644⟩⟩,⟨⟨Z286,Z4204,Z286,Z286⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5324 u90 90),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u7 Z1997 7),Z6074,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),(R Z7603 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4584 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z5433,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,Z6434,Z2194,Z2194⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z657,(R (R Z4990 u63 63) u127 127),Z657,Z657⟩,⟨(R u93 Z1581 93),(R Z5638 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2396,(R Z6833 u88 88),Z2396,Z2396⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5204 u90 90),Z882,Z882⟩,⟨Z1898,(R (R Z5858 u114 114) u124 124),Z1898,Z1898⟩,⟨Z2663,(R Z7168 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),(R Z4276 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1078,(R Z5365 u90 90),Z1078,Z1078⟩,⟨Z2044,Z6154,Z2044,Z2044⟩,⟨(R (R Z2930 u88 88) u128 128),Z7799,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4686 u114 114) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u28 Z1349 28),(R Z5479 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,(R (R Z6526 u52 52) u88 88),Z2235,Z2235⟩,Z3373⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5724 u63 63) u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2449,Z6884,Z2449,Z2449⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z5242,Z945,Z945⟩,⟨Z1925,Z5935,Z1925,Z1925⟩,⟨Z2757,Z7387,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4330,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5382 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z7842 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4915 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1396 28),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2256 36),Z6630,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3443⟩,⟨⟨(R u71 Z739 71),(R Z5078 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R (R Z5760 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6919,Z2487,Z2487⟩,Z3679⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4094,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z975 28),(R (R Z5301 u114 114) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨Z2825,Z7506,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4455,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u46 46),Z6370,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨Z599,(R Z4948 u90 90),Z599,Z599⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5618,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2339,(R Z6694 u52 52),Z2339,Z2339⟩,Z3501⟩,⟨⟨Z788,(R (R Z5101 u63 63) u127 127),Z788,Z788⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5795 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2550 121),Z6975,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z5121 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1802,(R (R Z5805 u114 114) u124 124),Z1802,Z1802⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6980 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5309 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨(R Z2851 u63 63),Z7541,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4468 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,Z6386,Z2167,Z2167⟩,(R u121 Z3059 121)⟩,⟨⟨Z629,(R Z4960 u114 114),Z629,Z629⟩,⟨(R u62 Z1513 62),(R Z5623 u124 124),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2347 u125 125),Z6713,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5189 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),(R (R Z5841 u114 114) u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2649,Z7077,Z2649,Z2649⟩⟩,⟨⟨Z291,(R Z4231 u114 114),Z291,Z291⟩,⟨(R u93 Z1051 93),(R Z5343 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2016 71),Z6090,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7673,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z457,Z4607,Z457,Z457⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5440,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2212,Z6466,Z2212,Z2212⟩,Z3326⟩,⟨⟨Z669,Z5017,Z669,Z669⟩,⟨(R u93 Z1591 93),(R Z5645 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2423,Z6859,Z2423,Z2423⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z912 u90 90) u114 114),Z5212,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1905,(R Z5864 u124 124),Z1905,Z1905⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z7225 u52 52),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4290 u90 90) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1087,(R Z5370 u90 90),Z1087,Z1087⟩,⟨Z2064,Z6182,Z2064,Z2064⟩,⟨(R u57 Z2942 57),(R Z7810 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4711,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,Z5490,Z1384,Z1384⟩,⟨Z2240,Z6582,Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5741 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z5266 u124 124),Z954,Z954⟩,⟨(R (R Z1949 u46 46) u54 54),Z5966,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),(R Z7437 u88 88),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4368 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z5388 u90 90) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6306 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7851 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4926,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1405 28),Z5603,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2281 76),(R Z6647 u52 52),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3454⟩,⟨⟨(R u71 Z748 71),(R Z5083 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1724 36),(R Z5774 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2503 u128 128),Z6931,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),(R (R Z5126 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1813 u100 100),(R (R Z5810 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2632,Z7016,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4167 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,(R Z5316 u90 90),Z1006,Z1006⟩,⟨(R u7 Z1986 7),Z6042,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,Z7561,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),Z4559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5412 u90 90),Z1203,Z1203⟩,⟨Z2180,Z6398,Z2180,Z2180⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u93 Z641 93),Z4981,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u62 Z1519 62),(R Z5630 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2384 126),(R Z6746 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5197 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5848 u124 124),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2656,Z7106,Z2656,Z2656⟩⟩,⟨⟨Z295,(R (R Z4251 u63 63) u127 127),Z295,Z295⟩,⟨(R u93 Z1058 93),(R Z5347 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2022 71),Z6114,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2907,(R Z7698 u88 88),Z2907,Z2907⟩⟩,⟨⟨(R Z461 u12 12),Z4635,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1300 28),(R Z5462 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,(R Z6498 u88 88),Z2223,Z2223⟩,Z3337⟩,⟨⟨(R Z678 u46 46),(R Z5027 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1612 28),(R Z5650 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2429,Z6865,Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R (R Z5221 u63 63) u127 127),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1914,(R Z5869 u124 124),Z1914,Z1914⟩,⟨Z2735,Z7314,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4307 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1100 u54 54),(R Z5375 u90 90),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2076,Z6206,Z2076,Z2076⟩,⟨(R u57 Z2946 57),Z7823,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1388 u92 92),(R Z5496 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2244 36),Z6606,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3417⟩,⟨⟨(R u7 Z719 7),Z5064,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6894,Z2472,Z2472⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,(R (R Z5276 u63 63) u127 127),Z967,Z967⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨(R u126 Z2800 126),Z7465,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4441,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5395 u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6330,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u76 Z590 76),(R Z4935 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5610,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2316 u46 46),(R Z6666 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3469⟩,⟨⟨Z762,(R (R (R Z5087 u63 63) u90 90) u127 127),Z762,Z762⟩,⟨Z1743,(R (R Z5782 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2507,Z6947,Z2507,Z2507⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z5150,Z808,Z808⟩,⟨Z1817,(R (R (R Z5816 u63 63) u124 124) u127 127),Z1817,Z1817⟩,⟨Z2640,Z7028,Z2640,Z2640⟩⟩,⟨⟨Z269,(R Z4190 u90 90),Z269,Z269⟩,⟨(R Z1019 u88 88),(R Z5320 u90 90),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u7 Z1993 7),(R Z6058 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),(R Z7582 u88 88),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4574,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1207,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1207,Z1207⟩,⟨Z2187,Z6422,Z2187,Z2187⟩,(R u126 Z3204 126)⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R (R Z1576 u29 29) u63 63),Z5635,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R u126 Z2391 126),Z6823,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z875,(R Z5201 u90 90),Z875,Z875⟩,⟨Z1894,(R (R (R Z5852 u63 63) u124 124) u127 127),Z1894,Z1894⟩,⟨Z2660,(R Z7156 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),(R Z4263 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1072,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1072,Z1072⟩,⟨Z2038,Z6138,Z2038,Z2038⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7727 u88 88),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4659,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,Z5469,Z1341,Z1341⟩,⟨Z2232,(R Z6514 u88 88),Z2232,Z2232⟩,Z3355⟩,⟨⟨Z689,(R (R Z5041 u63 63) u127 127),Z689,Z689⟩,⟨(R u28 Z1623 28),Z5712,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2438,Z6875,Z2438,Z2438⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z5239,Z941,Z941⟩,⟨Z1922,Z5883,Z1922,Z1922⟩,⟨(R Z2744 u54 54),Z7337,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z5379 u90 90),Z1112,Z1112⟩,⟨Z2080,Z6247,Z2080,Z2080⟩,⟨(R u121 Z2951 121),(R Z7830 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4905 u90 90),Z535,Z535⟩,⟨(R Z1392 u92 92),(R Z5504 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2250 36),(R Z6622 u52 52),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),(R Z5073 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6898,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3674⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4082,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z971,(R (R Z5291 u63 63) u127 127),Z971,Z971⟩,⟨Z1963,Z6002,Z1963,Z1963⟩,⟨(R u126 Z2813 126),Z7493,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4447 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5399 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,Z3018⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4942 u90 90),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u93 Z1485 93),Z5614,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2330,(R Z6683 u52 52),Z2330,Z2330⟩,Z3489⟩,⟨⟨(R Z783 u12 12),Z5095,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5787 u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2544 121),Z6955,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z5176 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),(R Z5833 u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2645,(R Z7034 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z287,Z4211,Z287,Z287⟩,⟨Z1023,(R (R Z5325 u90 90) u124 124),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z6078,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z7608,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4587 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),Z5434,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,(R Z6442 u52 52),Z2196,Z2196⟩,Z3318⟩,⟨⟨Z658,Z5002,Z658,Z658⟩,⟨(R u93 Z1582 93),(R Z5639 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2401,(R Z6834 u88 88),Z2401,Z2401⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z885,(R Z5205 u90 90),Z885,Z885⟩,⟨Z1899,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1899,Z1899⟩,⟨Z2664,(R Z7170 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),(R Z4278 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5366 u90 90),Z1079,Z1079⟩,⟨(R u36 Z2047 36),Z6158,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2933 57),Z7800,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R (R Z4688 u114 114) u124 124),Z493,Z493⟩,⟨Z1358,(R (R Z5480 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2236,(R Z6530 u88 88),Z2236,Z2236⟩,Z3375⟩,⟨⟨(R Z703 u94 94),(R Z5049 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5731 u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2450 u127 127),Z6885,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨Z947,Z5243,Z947,Z947⟩,⟨Z1928,(R Z5947 u52 52),Z1928,Z1928⟩,⟨Z2758,(R Z7390 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4347 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5383 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),Z6271,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7844 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4919 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1398 28),Z5598,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2259 36),Z6634,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3445⟩,⟨⟨(R u71 Z740 71),(R Z5079 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z5766 u124 124),Z1706,Z1706⟩,⟨Z2489,Z6920,Z2489,Z2489⟩,Z3689⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,⟨Z976,(R (R (R Z5302 u63 63) u114 114) u127 127),Z976,Z976⟩,⟨Z1972,Z6018,Z1972,Z1972⟩,⟨Z2826,Z7508,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R Z4462 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5403 u90 90) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),Z6374,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z603,(R (R Z4950 u90 90) u124 124),Z603,Z603⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5619 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z6698,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨(R u76 Z790 76),Z5116,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1765,(R Z5796 u114 114),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6976,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35927 ok35927)
