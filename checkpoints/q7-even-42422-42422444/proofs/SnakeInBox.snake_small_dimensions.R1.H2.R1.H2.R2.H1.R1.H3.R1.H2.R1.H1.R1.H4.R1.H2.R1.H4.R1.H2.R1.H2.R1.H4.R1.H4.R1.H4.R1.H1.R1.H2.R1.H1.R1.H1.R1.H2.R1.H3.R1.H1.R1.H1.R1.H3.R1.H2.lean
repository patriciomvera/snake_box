import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22145 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8264979113515059462196) (lf 155653) (lf 155653)) (node (lf 127555161342088) (lf 138003205521440) (lf 127555161342088) (lf 127555161342088)) (lf 1558295504352788506) (lf 3473791)) (node (node (lf 1155085) (lf 918836585679126586) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1130534362313244752) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1974505) (lf 1080969471201902599)) (node (node (lf 99516339626117) (lf 123153758814280) (lf 99516339626117) (lf 99516339626117)) (node (lf 48933703852101) (lf 8781559983183671934988) (lf 48933703852101) (lf 48933703852101)) (lf 7986798679) (lf 1080990363466727526)) (node (node (lf 121506572230797) (lf 138001997955080) (lf 121506572230797) (lf 121506572230797)) (node (lf 5839167571) (lf 972886383914582078) (lf 5839167571) (lf 5839167571)) (lf 3244331) (lf 810733701947621404))) (node (node (node (lf 1204363) (lf 98963160629300) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 138001998200870) (lf 1417261) (lf 1417261)) (lf 14832738461) (lf 83571944226840)) (node (node (lf 647215) (lf 1080966173606936634) (lf 647215) (lf 647215)) (node (lf 1126004372998078634) (lf 8191029983444245594120) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 630829) (lf 1008918473160097803)) (node (node (lf 18143619768341) (lf 981901273710936148) (lf 18143619768341) (lf 18143619768341)) (node (lf 58829979639883) (lf 972859988789952534) (lf 58829979639883) (lf 58829979639883)) (lf 1720444884563640414) (lf 7896017195049270280216)) (node (node (lf 12819095707) (lf 1130517865075179532) (lf 12819095707) (lf 12819095707)) (node (lf 121510599237829) (lf 1071975471858434136) (lf 121510599237829) (lf 121510599237829)) (lf 3457353) (lf 8855401011470265925660))) (node (node (node (lf 11074084997) (lf 8855401024664405458996) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 1130534359763107882) (lf 3288719399) (lf 3288719399)) (lf 1585320401457315920) (lf 1008900880973791243)) (node (node (lf 5436088337) (lf 963875880085143616) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 936857583271673864) (lf 1581121) (lf 1581121)) (lf 1966319) (lf 1008923973335646294)) (node (node (lf 5972893705) (lf 8486511200076538052698) (lf 5972893705) (lf 5972893705)) (node (lf 114912724082829) (lf 108861986177050) (lf 114912724082829) (lf 114912724082829)) (lf 3227913) (lf 864774699795087384)) (node (node (lf 2617548835) (lf 1130493676490096662) (lf 2617548835) (lf 2617548835)) (lf 122610110881991) (lf 3490135) (lf 810742498040643628))) (node (node (node (lf 1122313) (lf 1080962874132480052) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 138001998446660) (lf 16174686381) (lf 16174686381)) (lf 13208400238713586335782) (lf 981886982677020730)) (node (node (lf 12013707411) (lf 105560230625344) (lf 12013707411) (lf 12013707411)) (node (lf 55531042021443) (lf 8559982881516640485388) (lf 55531042021443) (lf 55531042021443)) (lf 132506722107568) (lf 123154362826848)) (node (node (lf 85232590957989897477251082) (lf 8855473106447699329120) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62127843418185) (lf 7231871364596804927524) (lf 62127843418185) (lf 62127843418185)) (lf 3244315) (lf 981868290106933272)) (node (node (lf 6912598055) (lf 1130507970409906202) (lf 6912598055) (lf 6912598055)) (lf 53332287234073) (lf 3309935) (lf 954857685714108460)))) (node (node (node (node (lf 548883) (lf 7896071253637961613364) (lf 548883) (lf 548883)) (node (lf 58827026571307) (lf 1130494776941264932) (lf 58827026571307) (lf 58827026571307)) (lf 9224371956933029675210) (lf 702645114081869848)) (node (node (lf 81000834017446539126980612) (lf 963872583295090746) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516135) (lf 1130534363923857512) (lf 516135) (lf 516135)) (lf 61030076604459) (lf 112159246352456)) (node (node (lf 7822230220957885309074) (lf 1080990361923141704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 48933166948361) (lf 891797398547021844) (lf 48933166948361) (lf 48933166948361)) (lf 2023639) (lf 702645109585575960)) (node (node (lf 990878240020267148) (lf 1130525561388253192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430150867) (lf 936857587298205764) (lf 14430150867) (lf 14430150867)) (lf 3260721) (lf 8043618171436002656284))) (node (node (node (lf 1597587) (lf 8043735278220454035508) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1130525563401519142) (lf 24741897609229) (lf 24741897609229)) (lf 69825498701911) (lf 83572212875288)) (node (node (lf 1302673) (lf 105561572573248) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 882780298318970888) (lf 1564735) (lf 1564735)) (lf 62129856929871) (lf 1080976069815566412)) (node (node (lf 2214797335) (lf 8855446078252865290324) (lf 2214797335) (lf 2214797335)) (node (lf 99740291233317385855918090) (lf 891803995751104534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3162371) (lf 8855247886883911794712)) (node (node (lf 14966841503) (lf 1130485979774369812) (lf 14966841503) (lf 14966841503)) (lf 990910679573217476) (lf 3178833) (lf 1008892085149630492))) (node (node (node (lf 13221601413) (lf 8855419039062914973748) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 1130517867491098672) (lf 7449468971) (lf 7449468971)) (lf 123709890961617) (lf 864790088797028363)) (node (node (lf 14026940557) (lf 963875881829974080) (lf 14026940557) (lf 14026940557)) (node (lf 4362477601) (lf 7969930263337716285448) (lf 4362477601) (lf 4362477601)) (lf 7584210993) (lf 117656804900950)) (node (node (lf 119307280490633) (lf 119853881786458) (lf 119307280490633) (lf 119307280490633)) (node (lf 990906280989769868) (lf 8191120065332397817882) (lf 990906280989769868) (lf 990906280989769868)) (lf 3293453) (lf 83569595187224)) (node (node (lf 11476967587) (lf 1130507970141470742) (lf 11476967587) (lf 11476967587)) (lf 9076798002144061571270) (lf 3539291) (lf 837764095402262572))) (node (node (node (lf 9740205143287027277830) (lf 7822284280641524072506) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16174686353) (lf 138002669551696) (lf 16174686353) (lf 16174686353)) (lf 9076870068535266394310) (lf 102263642112058)) (node (node (lf 14161240211) (lf 8855473088855513284672) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 1044912086343483404) (lf 55531042086981) (lf 55531042086981)) (lf 2023635) (lf 1080987064931844192)) (node (node (lf 8043492070650799079562) (lf 8456585316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101553310987325458780586000) (lf 891820489499508774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178785) (lf 8855446045267516456984)) (node (node (lf 11208532105) (lf 1130517866014703642) (lf 11208532105) (lf 11208532105)) (lf 123709622509721) (lf 3424627) (lf 963864884968865836)))) (node (node (node (node (lf 1138821) (lf 8486367063997741006900) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 138001998184484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832853205) (lf 864774695634010123)) (node (node (lf 6346382602072256233604) (lf 8855419042361449857082) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532533) (lf 7969660047360073564168) (lf 532533) (lf 532533)) (lf 876645) (lf 123154362794056)) (node (node (lf 1237015) (lf 131949851967560) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 1044916484389994516) (lf 57729796874249) (lf 57729796874249)) (lf 2015448) (lf 7527046284777389129752)) (node (node (lf 2214846487) (lf 137998104789004) (lf 2214846487) (lf 2214846487)) (node (lf 14430134419) (lf 7969930296323065118788) (lf 14430134419) (lf 14430134419)) (lf 3391803) (lf 8265006121918684200988))) (node (node (node (lf 872488965) (lf 954862084163272756) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1130507971483648042) (lf 97318390292621) (lf 97318390292621)) (lf 123160269373654) (lf 981870486713761799)) (node (node (lf 1187857) (lf 7896161332227578953792) (lf 1187857) (lf 1187857)) (node (lf 8523358271) (lf 999873890375434248) (lf 8523358271) (lf 8523358271)) (lf 69826438324327) (lf 1008922873824018516)) (node (node (lf 5972893719) (lf 981902373222563926) (lf 5972893719) (lf 5972893719)) (node (lf 112163810721930) (lf 891820488425766934) (lf 112163810721930) (lf 112163810721930)) (lf 3227907) (lf 837753102030815256)) (node (node (lf 53328528777241) (lf 1130496974890811412) (lf 53328528777241) (lf 53328528777241)) (lf 990910679573102740) (lf 3391829) (lf 85770363502620))) (node (node (node (lf 1105927) (lf 1008905279691817012) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1130511271360757822) (lf 1450033) (lf 1450033)) (lf 123709823844560) (lf 981883680853491723)) (node (node (lf 1204243) (lf 981890278997311552) (lf 1204243) (lf 1204243)) (node (lf 1581232) (lf 7010429357724455305228) (lf 1581232) (lf 1581232)) (lf 132507192074449) (lf 119853479051271)) (node (node (lf 118757524668552) (lf 8855473103149164445786) (lf 118757524668552) (lf 118757524668552)) (node (lf 7449747535) (lf 108863462703136) (lf 7449747535) (lf 7449747535)) (lf 3260687) (lf 8855355973274968883224)) (node (node (lf 1351717) (lf 1130522263792844822) (lf 1351717) (lf 1351717)) (lf 9076798002144061472918) (lf 3408225) (lf 8043645201829859950636))) (node (node (node (lf 106507) (lf 864793389747929146) (lf 106507) (lf 106507)) (node (lf 434227) (lf 138004682817646) (lf 434227) (lf 434227)) (lf 1908841) (lf 954868679756480523)) (node (node (lf 46732801155093) (lf 1080969472141819968) (lf 46732801155093) (lf 46732801155093)) (node (lf 954875284410613892) (lf 7453250294686092181516) (lf 954875284410613892) (lf 954875284410613892)) (lf 2056371) (lf 126452897726564)) (node (node (lf 1286173) (lf 1130488177992351752) (lf 1286173) (lf 1286173)) (node (lf 132506252353741) (lf 8191210146121038413866) (lf 132506252353741) (lf 132506252353741)) (lf 3178789) (lf 6862963500321660567580)) (node (node (lf 15637733513) (lf 137999715434528) (lf 15637733513) (lf 15637733513)) (lf 14564368537) (lf 3449251) (lf 981879283881033772)))) (node (node (node (node (lf 1138823) (lf 954862082686779444) (lf 1138823) (lf 1138823)) (node (lf 94569476931722) (lf 1130534359360454692) (lf 94569476931722) (lf 94569476931722)) (lf 15101305037) (lf 963853892201398296)) (node (node (lf 7527046286980775231620) (lf 102263037919290) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1414164371814629402) (lf 7231799291609604079624) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 925773) (lf 9060728904)) (node (node (lf 963853893275631750) (lf 112157300392012) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 50033081294923) (lf 936857584076980244) (lf 50033081294923) (lf 50033081294923)) (lf 2056379) (lf 774702705905336344)) (node (node (lf 6375596059) (lf 1130500272888872972) (lf 6375596059) (lf 6375596059)) (node (lf 12544182333624451366932) (lf 999913479773864016) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277119) (lf 981870486714122268))) (node (node (node (lf 2483134469) (lf 8265105214304626065460) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 1130517867088445482) (lf 96768634470540) (lf 96768634470540)) (lf 122610177982622) (lf 94567060275244)) (node (node (lf 2214731785) (lf 954868681233039424) (lf 2214731785) (lf 2214731785)) (node (lf 12886466746) (lf 891820487486242824) (lf 12886466746) (lf 12886466746)) (lf 69826438291503) (lf 1080980467862077524)) (node (node (lf 5972893717) (lf 1035945568885309526) (lf 5972893717) (lf 5972893717)) (node (lf 5436448843) (lf 1044943975268286486) (lf 5436448843) (lf 5436448843)) (lf 3449251) (lf 8265006119719660945432)) (node (node (lf 87046200935750735069642768) (lf 1130525562193559572) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12618104422856315822162) (lf 3359063) (lf 7822230229749414133804))) (node (node (node (lf 1122439) (lf 98964503035956) (lf 1122439) (lf 1122439)) (node (lf 91882494649641645491191824) (lf 1130522266477199422) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6778806309) (lf 864793387331960843)) (node (node (lf 3422773267) (lf 8486511185782886891584) (lf 3422773267) (lf 3422773267)) (node (lf 13624713411) (lf 6272586616372495335436) (lf 13624713411) (lf 13624713411)) (lf 132507124957392) (lf 119856096428122)) (node (node (lf 50031738740763) (lf 1080983765792981082) (lf 50031738740763) (lf 50031738740763)) (node (lf 1712209) (lf 108864805044256) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 8265123213309972791320)) (node (node (lf 12148121765) (lf 1130493676758532122) (lf 12148121765) (lf 12148121765)) (lf 48934106603593) (lf 3408231) (lf 918828888695078956))) (node (node (node (lf 1155211) (lf 864793391492759610) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 1130531063375659082) (lf 12148170915) (lf 12148170915)) (lf 62129454227529) (lf 1008911876090232843)) (node (node (lf 117110136283283) (lf 1008923970718318664) (lf 117110136283283) (lf 117110136283283)) (node (lf 117661100425350) (lf 8560172032700990390284) (lf 117661100425350) (lf 117661100425350)) (lf 2023543) (lf 131948912345099)) (node (node (lf 18143888187405) (lf 1130496974085505032) (lf 18143888187405) (lf 18143888187405)) (node (lf 123159329734800) (lf 891820491110121534) (lf 123159329734800) (lf 123159329734800)) (lf 3260711) (lf 774704904525938716)) (node (node (lf 15637815433) (lf 138001460477984) (lf 15637815433) (lf 15637815433)) (lf 52232909840411) (lf 3359103) (lf 1080958476085919788))))) (node (node (node (node (node (lf 286725) (lf 837768493851426868) (lf 286725) (lf 286725)) (node (lf 127555161325704) (lf 138003608223776) (lf 127555161325704) (lf 127555161325704)) (lf 12765570287405265141786) (lf 3506559)) (node (node (lf 42334217805837) (lf 954865384040333370) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148162724) (lf 1130534362850115672) (lf 12148162724) (lf 12148162724)) (lf 7449960523) (lf 1080969472745799744)) (node (node (lf 117110136348821) (lf 7114358856) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729796874309) (lf 675621310113693716) (lf 57729796874309) (lf 57729796874309)) (lf 974951) (lf 131948912394251)) (node (node (lf 86321998758028) (lf 1130514566271811592) (lf 86321998758028) (lf 86321998758028)) (node (lf 6107603027) (lf 999907981678854206) (lf 6107603027) (lf 6107603027)) (lf 3260715) (lf 810733703289798684))) (node (node (node (lf 1335435) (lf 8043699249423435006004) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 1130514568285077542) (lf 26941055131685) (lf 26941055131685)) (lf 1826911) (lf 1080947482513244184)) (node (node (lf 81605370723245044590002182) (lf 954868679756546112) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1126004372998078618) (lf 8559964864919107715080) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1957999) (lf 1008918476045942860)) (node (node (lf 13745439023113) (lf 8855419056655101018196) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829979607107) (lf 999881586956828694) (lf 58829979607107) (lf 58829979607107)) (lf 1720444884563640382) (lf 8264952076524132401176)) (node (node (lf 14966579355) (lf 1130525561656688652) (lf 14966579355) (lf 14966579355)) (node (lf 121510599237781) (lf 1044957172629045342) (lf 121510599237781) (lf 121510599237781)) (lf 3162443) (lf 8265123215508996046876))) (node (node (node (lf 13221568645) (lf 981883681524891700) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 1130507971886301232) (lf 4228259887) (lf 4228259887)) (lf 1585320401457315872) (lf 1035922481355735084)) (node (node (lf 5436219409) (lf 8486466149786613104704) (lf 5436219409) (lf 5436219409)) (node (lf 4362592305) (lf 972886380290703368) (lf 4362592305) (lf 4362592305)) (lf 16108085478) (lf 117656804687958)) (node (node (lf 84122774184073) (lf 8855446081551400173658) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912724033677) (lf 1044919782924877850) (lf 114912724033677) (lf 114912724033677)) (lf 3178765) (lf 918817891968155672)) (node (node (lf 2885984291) (lf 1130494776001740822) (lf 2885984291) (lf 2885984291)) (lf 122610110881943) (lf 3359067) (lf 810742499382820908))) (node (node (node (lf 9739988966106397196292) (lf 98964503085108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 132504104607917) (lf 1130514570298343492) (lf 132504104607917) (lf 132504104607917)) (lf 131407277777095) (lf 1008908580441292858)) (node (node (lf 10403111059) (lf 1080969471202197568) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 855760899175350284) (lf 46734412161093) (lf 46734412161093)) (lf 679987) (lf 123152013983755)) (node (node (lf 85232590957989897410068490) (lf 1035951068054077536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 62128917192781) (lf 972886382169751588) (lf 62128917192781) (lf 62128917192781)) (lf 3277083) (lf 1008889886126374936)) (node (node (lf 10847144907794593103878) (lf 1130511268944838682) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 123709622509781) (lf 3482023) (lf 954857686116761644)))) (node (node (node (node (lf 548899) (lf 8043645206227906461748) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 1130496975964553252) (lf 58827831877675) (lf 58827831877675)) (lf 9224371956933029609626) (lf 810731504870522904)) (node (node (lf 112711552868493) (lf 8265123232001670463546) (lf 112711552868493) (lf 112711552868493)) (node (lf 516119) (lf 5534689829625983565832) (lf 516119) (lf 516119)) (lf 58830516477995) (lf 116557292929096)) (node (node (lf 7822230218758660702340) (lf 126452293746760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 57729259970569) (lf 8559982885914686996500) (lf 57729259970569) (lf 57729259970569)) (lf 16577798361) (lf 702645111464624152)) (node (node (lf 120956816359564) (lf 1130534357481406472) (lf 120956816359564) (lf 120956816359564)) (node (lf 14698586323) (lf 972886384317235268) (lf 14698586323) (lf 14698586323)) (lf 3309873) (lf 8855274910680699322396))) (node (node (node (lf 1597603) (lf 8265096207105371308084) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 1130531060959739942) (lf 26941055082509) (lf 26941055082509)) (lf 69825364451415) (lf 810733703893778460)) (node (node (lf 1302667) (lf 8043699256020504772672) (lf 1302667) (lf 1302667)) (node (lf 4362592315) (lf 108860778217480) (lf 4362592315) (lf 4362592315)) (lf 62129856929839) (lf 112159246762060)) (node (node (lf 48930482233367) (lf 116555346903124) (lf 48930482233367) (lf 48930482233367)) (node (lf 99740291233317385788735498) (lf 8560036930209727168534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3187075) (lf 810731504266543128)) (node (node (lf 999903581552459926) (lf 1130488178797658132) (lf 999903581552459926) (lf 999903581552459926)) (lf 990910679573217428) (lf 3244369) (lf 8486511165991677591580))) (node (node (node (lf 11074183301) (lf 981883683269722164) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 1130525564072607792) (lf 4228243495) (lf 4228243495)) (lf 123709958095064) (lf 98965106786356)) (node (node (lf 11879456905) (lf 8265123235300205346880) (lf 11879456905) (lf 11879456905)) (node (lf 12953567408) (lf 8191291192222633558024) (lf 12953567408) (lf 12953567408)) (lf 62129856913457) (lf 117656200593419)) (node (node (lf 84122707067016) (lf 1080983764853358682) (lf 84122707067016) (lf 84122707067016)) (node (lf 990906280989720716) (lf 8781415875692177211418) (lf 990906280989720716) (lf 990906280989720716)) (lf 3162383) (lf 1080947480969412632)) (node (node (lf 11476983971) (lf 138001998069782) (lf 11476983971) (lf 11476983971)) (lf 8191327264458147414166) (lf 3277151) (lf 837764095804915756))) (node (node (node (lf 9731907717) (lf 7896071256936496496698) (lf 9731907717) (lf 9731907717)) (node (lf 132504104607889) (lf 138003206422616) (lf 132504104607889) (lf 132504104607889)) (lf 9076870068535266394278) (lf 102263037575179)) (node (node (lf 1220629) (lf 1035933475868033088) (lf 1220629) (lf 1220629)) (node (lf 117111747289283) (lf 7453232280287582666764) (lf 117111747289283) (lf 117111747289283)) (lf 2023603) (lf 1080987063388209163)) (node (node (lf 8043618172539944263818) (lf 1130480481410842632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 101553901283135817486237712) (lf 972886382303969318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211553) (lf 1008889887871205400)) (node (node (lf 15637733541) (lf 1130525562596212762) (lf 15637733541) (lf 15637733541)) (lf 14564384921) (lf 3473779) (lf 8486466138791496826924)))) (node (node (node (node (lf 1204357) (lf 864790091615698996) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1130514568150859812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14832853197) (lf 83571943997464)) (node (node (lf 7526974222789667537028) (lf 981886981804605498) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 434201) (lf 675614713043927048) (lf 434201) (lf 434201)) (lf 876621) (lf 9060515912)) (node (node (lf 5838675991) (lf 8855392030659290234956) (lf 5838675991) (lf 5838675991)) (node (lf 57730333745161) (lf 7010528441314304147476) (lf 57730333745161) (lf 57730333745161)) (lf 16510681304) (lf 8043555118842196099096)) (node (node (lf 4228128799) (lf 1130493675819008012) (lf 4228128799) (lf 4228128799)) (node (lf 14698569923) (lf 8560226106682844512324) (lf 14698569923) (lf 14698569923)) (lf 3506491) (lf 864776897073512476))) (node (node (node (lf 1409359877) (lf 8855392017465150701620) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1130511270018580522) (lf 95119232770189) (lf 95119232770189)) (lf 1008928926708973726) (lf 981870486713761803)) (node (node (lf 1140957193) (lf 8265096213702441074752) (lf 1140957193) (lf 1140957193)) (node (lf 8523341883) (lf 1044909887320227848) (lf 8523341883) (lf 8523341883)) (lf 61030076833871) (lf 116557293060180)) (node (node (lf 18143619751945) (lf 8855419057754612645974) (lf 18143619751945) (lf 18143619751945)) (node (lf 119860459298954) (lf 936857584211197974) (lf 119860459298954) (lf 119860459298954)) (lf 3252619) (lf 864774696171208728)) (node (node (lf 53330676293661) (lf 1130507970007253012) (lf 53330676293661) (lf 53330676293661)) (lf 1761367) (lf 3473749) (lf 1035913683316555804))) (node (node (node (lf 73735) (lf 8855446060660679245876) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 138001998397502) (lf 62126769446957) (lf 62126769446957)) (lf 6913040483) (lf 98965107228724)) (node (node (lf 1543675923) (lf 8855419045659984740416) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 891794099475218444) (lf 1597507) (lf 1597507)) (lf 132507192074417) (lf 119853479051275)) (node (node (lf 1269787) (lf 1035947769519194202) (lf 1269787) (lf 1269787)) (node (lf 6375989323) (lf 972874282441244704) (lf 6375989323) (lf 6375989323)) (lf 3293455) (lf 954846690597830680)) (node (node (lf 55528894341157) (lf 1130525562327777302) (lf 55528894341157) (lf 55528894341157)) (lf 9076798001593970114710) (lf 3440993) (lf 864785693569187884))) (node (node (node (lf 221195) (lf 8486367067296275890234) (lf 221195) (lf 221195)) (node (lf 483379) (lf 1130517869235929162) (lf 483379) (lf 483379)) (lf 62129454243941) (lf 981890277923356679)) (node (node (lf 46732801187861) (lf 1080976068271767624) (lf 46732801187861) (lf 46732801187861)) (node (lf 112163408068740) (lf 7453277316283856453644) (lf 112163408068740) (lf 112163408068740)) (lf 1859763) (lf 126450683117579)) (node (node (lf 18143888236565) (lf 137997836353544) (lf 18143888236565) (lf 18143888236565)) (node (lf 123709085556881) (lf 891817191635664944) (lf 123709085556881) (lf 123709085556881)) (lf 3162407) (lf 774704902646890524)) (node (node (lf 11879620745) (lf 137999849668640) (lf 11879620745) (lf 11879620745)) (lf 15101272217) (lf 3187075) (lf 1008900881242652716)))) (node (node (node (node (lf 1204359) (lf 963869282075738164) (lf 1204359) (lf 1204359)) (node (lf 102266125508746) (lf 1130496976098770982) (lf 102266125508746) (lf 102266125508746)) (lf 15101304989) (lf 981868290979348504)) (node (node (lf 385035) (lf 1035930175990972474) (lf 385035) (lf 385035)) (node (lf 1414164371814563866) (lf 891795198718427144) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 925741) (lf 963882479503720524)) (node (node (lf 963857191877664902) (lf 1080976068271964236) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 58829174317131) (lf 855766396733489174) (lf 58829174317131) (lf 58829174317131)) (lf 2056413) (lf 7084360455804573614104)) (node (node (lf 4228112407) (lf 1130507969470382092) (lf 4228112407) (lf 4228112407)) (node (lf 1531270608053633044) (lf 1044949476047650896) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935) (lf 954848889621086236))) (node (node (node (lf 4630814725) (lf 963869283015376948) (lf 4630814725) (lf 4630814725)) (node (lf 95119165653132) (lf 1130522265135022122) (lf 95119165653132) (lf 95119165653132)) (lf 1843297) (lf 963864887317676076)) (node (node (lf 3288473609) (lf 8855392024062220468288) (lf 3288473609) (lf 3288473609)) (node (lf 105565935583390) (lf 7674728314962298044424) (lf 105565935583390) (lf 105565935583390)) (lf 110621361578709332299202606) (lf 116557293273172)) (node (node (lf 2214797321) (lf 8855473100950141190230) (lf 2214797321) (lf 2214797321)) (node (lf 44535388921869) (lf 8191291199919214952470) (lf 44535388921869) (lf 44535388921869)) (lf 3383707) (lf 864774698050256920)) (node (node (lf 87046201075363972919820304) (lf 1130534358286712852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103367511432038939215151126) (lf 3408215) (lf 7896017206044386557996))) (node (node (node (lf 1237127) (lf 1035926877456089140) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333678096) (lf 1130525565012131902) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1892455) (lf 918836587893719098)) (node (node (lf 5570256915) (lf 8855446067257749012544) (lf 5570256915) (lf 5570256915)) (node (lf 13624729795) (lf 7010456379322219577356) (lf 13624729795) (lf 13624729795)) (lf 132507124957360) (lf 119855828156506)) (node (node (lf 50031738707987) (lf 123152416669792) (lf 50031738707987) (lf 50031738707987)) (node (lf 53331750412361) (lf 1044942872669356064) (lf 53331750412361) (lf 53331750412361)) (lf 3277079) (lf 981868288362102808)) (node (node (lf 12148056197) (lf 1130494776270176282) (lf 12148056197) (lf 12148056197)) (lf 48934106603545) (lf 3457383) (lf 918828889097732140))) (node (node (node (lf 1269899) (lf 981886979388538938) (lf 1269899) (lf 1269899)) (node (lf 12148170899) (lf 1130534361910591562) (lf 12148170899) (lf 12148170899)) (lf 16175145191) (lf 105559827677195)) (node (node (lf 99516339658901) (lf 117656200593480) (lf 99516339658901) (lf 99516339658901)) (node (lf 126457193447558) (lf 909835985775837196) (lf 126457193447558) (lf 126457193447558)) (lf 8523800679) (lf 9060728932)) (node (node (lf 1279039888305635340) (lf 1130500272620437512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 131955422757008) (lf 7969876249829001691198) (lf 131955422757008) (lf 131955422757008)) (lf 3309863) (lf 774704904928591900)) (node (node (lf 96768164659336) (lf 16845946912) (lf 96768164659336) (lf 96768164659336)) (lf 1558297154224275530) (lf 3383707) (lf 94566456524844))))) (node (node (node (node (node (lf 548869) (lf 864790089333997620) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 138004279394336) (lf 1400875) (lf 1400875)) (lf 122610245066907) (lf 9060286475)) (node (node (lf 80999653353768227677749252) (lf 8043744288718243676218) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148162708) (lf 1130531064717836382) (lf 12148162708) (lf 12148162708)) (lf 7449960491) (lf 105561572507659)) (node (node (lf 117110136283269) (lf 131948912345160) (lf 117110136283269) (lf 117110136283269)) (node (lf 44535120437257) (lf 891795199523733524) (lf 44535120437257) (lf 44535120437257)) (lf 974935) (lf 131949851967499)) (node (node (lf 120956816408724) (lf 1130517864806744072) (lf 120956816408724) (lf 120956816408724)) (node (lf 5704933395) (lf 1044943977952641086) (lf 5704933395) (lf 5704933395)) (lf 3178801) (lf 7084387479601361141788))) (node (node (node (lf 1597579) (lf 918833287144243252) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1130517866820010022) (lf 26941055131661) (lf 26941055131661)) (lf 53332690034775) (lf 83571944439832)) (node (node (lf 1187979) (lf 105559827742784) (lf 1187979) (lf 1187979)) (node (lf 1126002723126591642) (lf 747672307484590088) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129856929895) (lf 112156897542155)) (node (node (lf 1677910037) (lf 981901275455766612) (lf 1677910037) (lf 1677910037)) (node (lf 99739700883462732043010058) (lf 1044917583901622294) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1720444884563509310) (lf 810731502521712664)) (node (node (lf 12819095703) (lf 1130531059214909452) (lf 12819095703) (lf 12819095703)) (node (lf 119311307415701) (lf 8560262142076933308496) (lf 119311307415701) (lf 119311307415701)) (lf 3195211) (lf 8486484144393913319452))) (node (node (node (lf 10000375941) (lf 8486484157588052852788) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 138001998282800) (lf 3154468903) (lf 3154468903)) (lf 1585320401054597152) (lf 94567328989228)) (node (node (lf 9731940489) (lf 963875880487796800) (lf 9731940489) (lf 9731940489)) (node (lf 4362592289) (lf 999907978054975496) (lf 4362592289) (lf 4362592289)) (lf 1958118) (lf 117654858416139)) (node (node (lf 119307280507029) (lf 1008926171754922074) (lf 119307280507029) (lf 119307280507029)) (node (lf 121509793800333) (lf 7010528444612839030810) (lf 121509793800333) (lf 121509793800333)) (lf 3195149) (lf 963853888912949272)) (node (node (lf 2886000675) (lf 1130496975025029142) (lf 2886000675) (lf 2886000675)) (lf 119311441649815) (lf 3391835) (lf 7084387488397454164012))) (node (node (node (lf 79791760533807327459983364) (lf 1080962875072053300) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 132503030833297) (lf 1130534361507938372) (lf 132503030833297) (lf 132503030833297)) (lf 131407277777063) (lf 102263641948218)) (node (node (lf 12013723795) (lf 105561572802624) (lf 12013723795) (lf 12013723795)) (node (lf 55530505183301) (lf 108861046652940) (lf 55530505183301) (lf 55530505183301)) (lf 1666396739890462770) (lf 1035951068658057312)) (node (node (lf 102815008792731) (lf 1080987064327864416) (lf 102815008792731) (lf 102815008792731)) (node (lf 62128917192777) (lf 891817190964576294) (lf 62128917192777) (lf 62128917192777)) (lf 3375389) (lf 8486511163792654336024)) (node (node (lf 126455045701766) (lf 138001998102554) (lf 126455045701766) (lf 126455045701766)) (lf 14564384981) (lf 3359091) (lf 8043744281021662281772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265006135112823734324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 1130500274499485732) (lf 58827831894059) (lf 58827831894059)) (lf 9224362949183415074970) (lf 837753102903230488)) (node (node (lf 112711552835717) (lf 8486484160886587736122) (lf 112711552835717) (lf 112711552835717)) (node (lf 319511) (lf 666607513789169672) (lf 319511) (lf 319511)) (lf 13355938164155175485482) (lf 117656804573256)) (node (node (lf 7822230220957683957892) (lf 131948912394312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 57730333810761) (lf 855765297221861396) (lf 57730333810761) (lf 57730333810761)) (lf 16510681304) (lf 6641602569237720039448)) (node (node (lf 1302559) (lf 1130485979237498892) (lf 1302559) (lf 1302559)) (node (lf 14295916739) (lf 999907982081507396) (lf 14295916739) (lf 14295916739)) (lf 3522869) (lf 837755301054070812))) (node (node (node (lf 7158066364012550996100) (lf 954862083760619572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703013) (lf 1130534359494672422) (lf 3288703013) (lf 3288703013)) (lf 105785658228184424664121374) (lf 864776894657298443)) (node (node (lf 1302663) (lf 8265060184905422045248) (lf 1302663) (lf 1302663)) (node (lf 69823350956091) (lf 936823494652723208) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574823) (lf 112158642372619)) (node (node (lf 1677910025) (lf 116556689080404) (lf 1677910025) (lf 1677910025)) (node (lf 120410282221763) (lf 891817189890834454) (lf 120410282221763) (lf 120410282221763)) (lf 3195139) (lf 7084387477402337886232)) (node (node (lf 53328528793625) (lf 1130493676355878932) (lf 53328528793625) (lf 53328528793625)) (lf 972894631594852500) (lf 3342673) (lf 8855446047466539712540))) (node (node (node (lf 13221666949) (lf 1008905279289163828) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1130531061630828592) (lf 7449468967) (lf 7449468967)) (lf 123709958095056) (lf 954862086109429812)) (node (node (lf 14026940553) (lf 981890278594658368) (lf 14026940553) (lf 14026940553)) (node (lf 1581246) (lf 8560226073697495678984) (lf 1581246) (lf 1581246)) (lf 62129856716849) (lf 1008926169741606923)) (node (node (lf 972861642219094152) (lf 119855223963738) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5436465227) (lf 8560172040397571784730) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 83571340017688)) (node (node (lf 12013887651) (lf 1130514567211335702) (lf 12013887651) (lf 12013887651)) (lf 9076798002144061571222) (lf 3318163) (lf 837764097147093036))) (node (node (node (lf 684626317392527492) (lf 8043645209526441345082) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1080969475564863632) (lf 138003609075806) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 9076843046387410583718) (lf 102263910547514)) (node (node (lf 29139004497941) (lf 1080969471202246720) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289221) (lf 7010528436916257636364) (lf 117111747289221) (lf 117111747289221)) (lf 2056419) (lf 123154363039840)) (node (node (lf 8043618171440365453450) (lf 1130484879457419272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101553901350691461298487312) (lf 999907980068241446) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244321) (lf 1080947480969642008)) (node (node (lf 11879637129) (lf 1130531060154433562) (lf 11879637129) (lf 11879637129)) (lf 15101272277) (lf 3506547) (lf 963864885371519020)))) (node (node (node (node (lf 1335429) (lf 8855301945472603127860) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1130525563267301412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14832853149) (lf 918817895927611416)) (node (node (lf 7527046280383705464964) (lf 1008908579568877626) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532505) (lf 6124994647185017716744) (lf 532505) (lf 532505)) (lf 876589) (lf 126452897726536)) (node (node (lf 84023517438318590189256710) (lf 1008918473428697164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12101532535098593321028) (lf 891820488291549204) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1900760) (lf 8264916047727113371672)) (node (node (lf 2080595991) (lf 1130494775330652172) (lf 2080595991) (lf 2080595991)) (node (lf 1531272257522516036) (lf 8560262135479863541828) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522875) (lf 864776897476165660))) (node (node (node (lf 2483101701) (lf 954862085505450036) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 138001998233642) (lf 97318390243469) (lf 97318390243469)) (lf 123160269373598) (lf 85770362912779)) (node (node (lf 2214731789) (lf 954868680830386240) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705567) (lf 891803994811580424) (lf 69823216705567) (lf 69823216705567)) (lf 69826438324303) (lf 116554944118795)) (node (node (lf 2214797333) (lf 981902374967394390) (lf 2214797333) (lf 2214797333)) (node (lf 119860392116362) (lf 972886381230227478) (lf 119860392116362) (lf 119860392116362)) (lf 3285391) (lf 7822284261949826400280)) (node (node (lf 53330676293657) (lf 138001998053396) (lf 53330676293657) (lf 53330676293657)) (lf 52232775721043) (lf 3490133) (lf 1080949680932519964))) (node (node (node (lf 188423) (lf 98963160858676) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 1130514569895690302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 7181492323) (lf 98964502642699)) (node (node (lf 1812111379) (lf 981890280339488832) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 8559955859918876213260) (lf 5033730115) (lf 5033730115)) (lf 132507191877809) (lf 119855827992666)) (node (node (lf 50029725442067) (lf 1080983764853407834) (lf 50029725442067) (lf 50029725442067)) (node (lf 7449731147) (lf 108864402341920) (lf 7449731147) (lf 7449731147)) (lf 3326223) (lf 8043744270026546003992)) (node (node (lf 10773348923200854310916) (lf 1130534358420930582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1777753) (lf 3490145) (lf 864785694911365164))) (node (node (node (lf 352267) (lf 864793390150582330) (lf 352267) (lf 352267)) (node (lf 417811) (lf 1130522267282505802) (lf 417811) (lf 417811)) (lf 57731273498697) (lf 981890277923356683)) (node (node (lf 99516071190675) (lf 1080980466318344264) (lf 99516071190675) (lf 99516071190675)) (node (lf 116561454579844) (lf 891817189219745804) (lf 116561454579844) (lf 116561454579844)) (lf 1728691) (lf 7114358795)) (node (node (lf 18143888236557) (lf 1130493675550572552) (lf 18143888236557) (lf 18143888236557)) (node (lf 132505178579089) (lf 7969849220534656024624) (lf 132505178579089) (lf 132505178579089)) (lf 3211559) (lf 7895981168451274506268)) (node (node (lf 15637815461) (lf 138000118136864) (lf 15637815461) (lf 15637815461)) (lf 1008925627905638552) (lf 3219847) (lf 1008900881645305900)))) (node (node (node (node (lf 1335431) (lf 1008905279020531764) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 1130500274633703462) (lf 837764100167843978) (lf 837764100167843978)) (lf 14832804045) (lf 1008889888475185176)) (node (node (lf 647179) (lf 1035930177333149754) (lf 647179) (lf 647179)) (node (lf 1414162721943142426) (lf 7674521149379438624776) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 827469) (lf 981896874993221643)) (node (node (lf 963857191810515078) (lf 1080976068272013388) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 50032947060803) (lf 882787994900365334) (lf 50032947060803) (lf 50032947060803)) (lf 2048220) (lf 7527082313574408159256)) (node (node (lf 6375858207) (lf 138001997987852) (lf 6375858207) (lf 6375858207)) (node (lf 1531272257522401300) (lf 999917877820375128) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3547567) (lf 8855392004271011168284))) (node (node (node (lf 9463472261) (lf 8486466143189543338036) (lf 9463472261) (lf 9463472261)) (node (lf 96768634421388) (lf 1130525563669954602) (lf 96768634421388) (lf 96768634421388)) (lf 53332690018385) (lf 981879282806915079)) (node (node (lf 5435957257) (lf 954868682575216704) (lf 5435957257) (lf 5435957257)) (node (lf 12886466718) (lf 7969876220142187741192) (lf 12886466718) (lf 12886466718)) (lf 16108085478) (lf 116556688949259)) (node (node (lf 48930482233353) (lf 1080981566769725526) (lf 48930482233353) (lf 48930482233353)) (node (lf 114912724082885) (lf 765696601867157530) (lf 114912724082885) (lf 114912724082885)) (lf 3178761) (lf 8486367048604578218008)) (node (node (lf 87046201075363972919787536) (lf 1130488178931875862) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 12618104419557713788950) (lf 3424599) (lf 8043591158634331406380))) (node (node (node (lf 1368199) (lf 8855473082258443518004) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 1130531062570352702) (lf 12953460909) (lf 12953460909)) (lf 61029942616103) (lf 981886982408585274)) (node (node (lf 10134659219) (lf 1008911878103760960) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 891797398010150924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507124760752) (lf 119855223881739)) (node (node (lf 85231410240267290920763402) (lf 1080987063388242016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62128917192783) (lf 118760544075808) (lf 62128917192783) (lf 62128917192783)) (lf 3162395) (lf 8486484142194890063896)) (node (node (lf 810742502000967812) (lf 1130496975293464602) (lf 810742502000967812) (lf 810742502000967812)) (lf 53332287348809) (lf 3506539) (lf 8855355984270085161004))) (node (node (node (lf 1400971) (lf 102263037689914) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 1130525566220091472) (lf 12550824099) (lf 12550824099)) (lf 16175145191) (lf 105560230330375)) (node (node (lf 99516071190661) (lf 1008926169741606984) (lf 99516071190661) (lf 99516071190661)) (node (lf 126458200121478) (lf 7674755338759085572108) (lf 126458200121478) (lf 126458200121478)) (lf 8523800663) (lf 8456536075)) (node (node (lf 1279038238836817932) (lf 1130507969201946632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 131956429430928) (lf 8560172060188781084734) (lf 131956429430928) (lf 131956429430928)) (lf 3162411) (lf 7084360458003596869660)) (node (node (lf 127555161342116) (lf 138002265882656) (lf 127555161342116) (lf 127555161342116)) (lf 1558297154224275482) (lf 3408255) (lf 1080958476085968940))))) (node (node (node (node (node (lf 286739) (lf 7822284277342989189172) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 138004682096672) (lf 32438747504683) (lf 32438747504683)) (lf 122610245001371) (lf 702645113813434392)) (node (node (lf 81000833945388945089052676) (lf 8855401027962940342330) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148048020) (lf 1130534363252768862) (lf 12148048020) (lf 12148048020)) (lf 7181262891) (lf 105562445430848)) (node (node (lf 7822122132367603810436) (lf 126450951569480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 57730333745221) (lf 7010456383720266088468) (lf 57730333745221) (lf 57730333745221)) (lf 2023655) (lf 6641530511643681980440)) (node (node (lf 120956816408716) (lf 1130522262853320712) (lf 120956816408716) (lf 120956816408716)) (node (lf 6107619411) (lf 8781650082664010203198) (lf 6107619411) (lf 6107619411)) (lf 3244337) (lf 7527109337371195686940))) (node (node (node (lf 1335443) (lf 7896161325630509187124) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 1130522264866586662) (lf 3288703019) (lf 3288703019)) (lf 69825498701915) (lf 83571339624459)) (node (node (lf 1187975) (lf 105560230395968) (lf 1187975) (lf 1187975)) (node (lf 9224227823600260169882) (lf 855758700152094728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 69826572574827) (lf 112157300195339)) (node (node (lf 18143619768329) (lf 1008922871475208276) (lf 18143619768329) (lf 18143619768329)) (node (lf 99740291179273090748661770) (lf 7231862349700968775702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1720444884026638398) (lf 810731502924365848)) (node (node (lf 14966579351) (lf 1130534357749841932) (lf 14966579351) (lf 14966579351)) (lf 121510330671253) (lf 3260747) (lf 981870489130188828))) (node (node (node (lf 11074117765) (lf 981883681927544884) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1130514568956166192) (lf 4228243499) (lf 4228243499)) (lf 123710025179345) (lf 837768490630152203)) (node (node (lf 11879456909) (lf 8855401031261475225664) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 1044943974328762376) (lf 35738356162593) (lf 35738356162593)) (lf 1974385) (lf 1080981567373705302)) (node (node (lf 119307280507017) (lf 1035947767908565082) (lf 119307280507017) (lf 119307280507017)) (node (lf 990906280989769924) (lf 7674611231267590848538) (lf 990906280989769924) (lf 990906280989769924)) (lf 3244301) (lf 1008889885857742872)) (node (node (lf 11208532131) (lf 1130500273559961622) (lf 11208532131) (lf 11208532131)) (lf 122609976533143) (lf 3490139) (lf 8043618180232095678508))) (node (node (node (lf 9740205138888510980100) (lf 864793387868880954) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817457) (lf 138002266898506) (lf 16174817457) (lf 16174817457)) (lf 131407143297191) (lf 102263910383674)) (node (node (lf 14161207443) (lf 1035933474525855808) (lf 14161207443) (lf 14161207443)) (node (lf 55531042054213) (lf 909804095509102604) (lf 55531042054213) (lf 55531042054213)) (lf 2056439) (lf 123152416636939)) (node (node (lf 6862900449933387776138) (lf 131948912394340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 53331750363153) (lf 8560145025396877279270) (lf 53331750363153) (lf 53331750363153)) (lf 3522845) (lf 1008889886529028120)) (node (node (lf 11879637157) (lf 1130514567479771162) (lf 11879637157) (lf 11879637157)) (lf 15101272279) (lf 3391859) (lf 8265105209906579554348)))) (node (node (node (node (lf 1106053) (lf 864790091213045812) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 1130507971080994852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101305051) (lf 864774700399067160)) (node (node (lf 112711552966797) (lf 981886980462428218) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228177943) (lf 891794099206782984) (lf 4228177943) (lf 4228177943)) (lf 925803) (lf 119855827861576)) (node (node (lf 7822230220957885309060) (lf 8456585288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 48933703852041) (lf 108861583523860) (lf 48933703852041) (lf 48933703852041)) (lf 2015464) (lf 7084324427007554584600)) (node (node (lf 2214846491) (lf 1130488178260787212) (lf 2214846491) (lf 2214846491)) (node (lf 14698602707) (lf 1044943978355294276) (lf 14698602707) (lf 14698602707)) (lf 3359035) (lf 8043645193033766928412))) (node (node (node (lf 1089541) (lf 8486457135990288580660) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1130500274902138922) (lf 97318390292645) (lf 97318390292645)) (lf 105785658223678075989245982) (lf 954848891969896476)) (node (node (lf 86871083401350) (lf 918839883811356736) (lf 86871083401350) (lf 86871083401350)) (node (lf 4362592303) (lf 972852292208558088) (lf 4362592303) (lf 4362592303)) (lf 69826572574799) (lf 112159515197516)) (node (node (lf 48929945346057) (lf 8265123247394833252438) (lf 48929945346057) (lf 48929945346057)) (node (lf 981896882577490058) (lf 8560145016600784257046) (lf 981896882577490058) (lf 981896882577490058)) (lf 3219847) (lf 8264979098121896673304)) (node (node (lf 35736342732825) (lf 1130494775867523092) (lf 35736342732825) (lf 35736342732825)) (lf 990909030104334484) (lf 3375445) (lf 85769021325340))) (node (node (node (lf 13221798021) (lf 8486511179185817124916) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 1130534360165761072) (lf 7449600047) (lf 7449600047)) (lf 123709958062288) (lf 963869285364187188)) (node (node (lf 14027202705) (lf 8486484164185122619456) (lf 14027202705) (lf 14027202705)) (node (lf 12953567408) (lf 8560262102494514708488) (lf 12953567408) (lf 12953567408)) (lf 62129454063665) (lf 1008926172627337306)) (node (node (lf 118757524684936) (lf 1035947768177016922) (lf 118757524684936) (lf 118757524684936)) (node (lf 6376005711) (lf 855777391849848864) (lf 6376005711) (lf 6376005711)) (lf 3244303) (lf 918817893578801176)) (node (node (lf 15235113123) (lf 1130517865746268182) (lf 15235113123) (lf 15235113123)) (lf 9076770979996205891734) (lf 3375457) (lf 864785691287486508))) (node (node (node (lf 1138699) (lf 8265006138411358617658) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 138004280164456) (lf 1466419) (lf 1466419)) (lf 9076870067985174806694) (lf 918839882200645643)) (node (node (lf 46731190542357) (lf 105561572851776) (lf 46731190542357) (lf 46731190542357)) (node (lf 116561924366530) (lf 891806194103304204) (lf 116561924366530) (lf 116561924366530)) (lf 2056403) (lf 123153758814219)) (node (node (lf 8043618172539877081226) (lf 1130485978969063432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101553901350691461298454544) (lf 7674701312056231444522) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277089) (lf 1035911484293300248)) (node (node (lf 15637815463) (lf 1130534358689366042) (lf 15637815463) (lf 15637815463)) (lf 123709622493337) (lf 3252619) (lf 981879283478380588)))) (node (node (node (node (lf 1597573) (lf 864790092957876276) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 1130531060825522212) (lf 102815948431523) (lf 102815948431523)) (lf 15101305045) (lf 954846692946640920)) (node (node (lf 7527046286980976582794) (lf 102261695742010) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638576050203) (lf 7010438362724686807048) (lf 34638576050203) (lf 34638576050203)) (lf 925797) (lf 131950455947336)) (node (node (lf 711652314142883974) (lf 8855446073854818779212) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1663051) (lf 8560172037099036901396) (lf 1663051) (lf 1663051)) (lf 2056411) (lf 774702705502683160)) (node (node (lf 4228112411) (lf 1130496974353940492) (lf 4228112411) (lf 4228112411)) (node (lf 1531272257522515988) (lf 972891882009591888) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244351) (lf 864776898818342940))) (node (node (node (lf 4630585349) (lf 8043744285419708792884) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470564) (lf 1130514568553513002) (lf 96768634470564) (lf 96768634470564)) (lf 123160269340830) (lf 837764098019508268)) (node (node (lf 5435957261) (lf 8486457142587358347328) (lf 5435957261) (lf 5435957261)) (node (lf 96114251527134608856825886) (lf 891817188951310344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 69826438324271) (lf 116555346771979)) (node (node (lf 1677893641) (lf 8855446079352376918102) (lf 1677893641) (lf 1677893641)) (node (lf 1679437) (lf 999907978994499606) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 8043645190834743672856)) (node (node (lf 87045020344130017658339344) (lf 1130514567077117972) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 52232775720983) (lf 3539285) (lf 810742495758942252))) (node (node (node (lf 319495) (lf 1080962874132430900) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 1130517868430622782) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6778806341) (lf 864793387331960839)) (node (node (lf 1812127763) (lf 1008911876358930496) (lf 1812127763) (lf 1812127763)) (node (lf 13356277955) (lf 7453160222693544607756) (lf 13356277955) (lf 13356277955)) (lf 132506789224625) (lf 119853881704459)) (node (node (lf 50031738724379) (lf 119855224012890) (lf 50031738724379) (lf 50031738724379)) (node (lf 7449862223) (lf 972881979022753824) (lf 7449862223) (lf 7449862223)) (lf 3162391) (lf 8265105198911463276568)) (node (node (lf 12148056227) (lf 137999044313114) (lf 12148056227) (lf 12148056227)) (lf 53332287348821) (lf 3514795) (lf 94564711465004))) (node (node (node (lf 614411) (lf 8855301948771138011194) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 1130525565817438282) (lf 12550840499) (lf 12550840499)) (lf 62129454243913) (lf 1008911878707740736)) (node (node (lf 99516339626131) (lf 981902372551442504) (lf 99516339626131) (lf 99516339626131)) (node (lf 116561924366468) (lf 7453340366678639755276) (lf 116561924366468) (lf 116561924366468)) (lf 1126035161941164210) (lf 131950455947364)) (node (node (lf 15944730714125) (lf 1130494775062216712) (lf 15944730714125) (lf 15944730714125)) (node (lf 131956429430988) (lf 972886382975057968) (lf 131956429430988) (lf 131956429430988)) (lf 3227943) (lf 8043555121041219354652)) (node (node (lf 15637717129) (lf 138000520839200) (lf 15637717129) (lf 15637717129)) (lf 1794139) (lf 3416479) (lf 94565114347564)))) (node (node (node (node (lf 1597575) (lf 98962757976116) (lf 1597575) (lf 1597575)) (node (lf 102266058326154) (lf 1130507971215212582) (lf 102266058326154) (lf 102266058326154)) (lf 14832803997) (lf 1008889888743620632)) (node (node (lf 647199) (lf 102263037968442) (lf 647199) (lf 647199)) (node (lf 105015911211163) (lf 7969669054559328321544) (lf 105015911211163) (lf 105015911211163)) (lf 827437) (lf 981896878281670732)) (node (node (lf 1253401) (lf 1080976069211586636) (lf 1253401) (lf 1253401)) (node (lf 58829979623499) (lf 936831191234117654) (lf 58829979623499) (lf 58829979623499)) (lf 69826438225983) (lf 7822230218754297856024)) (node (node (lf 10671579287) (lf 1130514566540247052) (lf 10671579287) (lf 10671579287)) (node (lf 121510330785989) (lf 1044953874094162008) (lf 121510330785989) (lf 121510330785989)) (lf 3408201) (lf 8043744272225569259548))) (node (node (node (lf 10000343173) (lf 963869283418030132) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 1130531061228175402) (lf 3288719403) (lf 3288719403)) (lf 53332689952801) (lf 981879286095626284)) (node (node (lf 3288604689) (lf 8043744292016778559552) (lf 3288604689) (lf 3288604689)) (node (lf 12819316894) (lf 8560172030501967134728) (lf 12819316894) (lf 12819316894)) (lf 16108085478) (lf 981902375571374166)) (node (node (lf 5972959257) (lf 1008926170010091610) (lf 5972959257) (lf 5972959257)) (node (lf 121510062301387) (lf 855768595756744730) (lf 121510062301387) (lf 121510062301387)) (lf 3211529) (lf 8855301930079440338968)) (node (node (lf 1335331) (lf 137998775877654) (lf 1335331) (lf 1335331)) (lf 12618104422856315822102) (lf 3473751) (lf 8264952087519248678956))) (node (node (node (lf 1630343) (lf 1035926878798266420) (lf 1630343) (lf 1630343)) (node (lf 11879686289) (lf 1130534361105285182) (lf 11879686289) (lf 11879686289)) (lf 13208400242012188368994) (lf 981886979388424203)) (node (node (lf 10403094675) (lf 1035933474257403968) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 7453178237092054122508) (lf 1613893) (lf 1613893)) (lf 1085498367650955440) (lf 119856096591962)) (node (node (lf 85232590831888008332066826) (lf 1035951066711900256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 53331750395977) (lf 127556637229088) (lf 53331750395977) (lf 53331750395977)) (lf 3195163) (lf 8855419023669752184856)) (node (node (lf 6912532515) (lf 1130500273828397082) (lf 6912532515) (lf 6912532515)) (lf 53332287332425) (lf 3285391) (lf 8043735273822407524396))) (node (node (node (lf 1663115) (lf 8043699252721969889338) (lf 1663115) (lf 1663115)) (node (lf 3557072917) (lf 1130531063778312272) (lf 3557072917) (lf 3557072917)) (lf 1908967) (lf 105560230330379)) (node (node (lf 117110136316053) (lf 119855223881800) (lf 117110136316053) (lf 117110136316053)) (node (lf 1035945575395639430) (lf 8191264172823892541452) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1040503) (lf 126450951569419)) (node (node (lf 86322065875085) (lf 1130511267736879112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728595) (lf 936857586895552574) (lf 1728595) (lf 1728595)) (lf 3195179) (lf 810733701544968220)) (node (node (lf 127554490237064) (lf 138002668584992) (lf 127554490237064) (lf 127554490237064)) (lf 1558297154224209946) (lf 3441023) (lf 94566456573996))))))
set_option maxRecDepth 524288 in
private def p22145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31f615482cb03ce0a244ed4c7b85520acc15582cd11dd30060cf8c0098ef01ec28b851918ed31e603d85170a3200c4019899b136631de06f817f02d931d60d08c1098e709cc159829898e30d0c04a45958b2a16742e483fc98df277424489e6976b2ed44b84c6d84a20822635c4ed09ce1314260847d08d931a611f82411435319e28c82b898b30d4c62c4c53818a31025fac0a901562fd24d6c9ad02422702115c22b18a6265a632c517146e2f2451a4c638a2e0ccc62a833718c300c4043422b845608945054c5f8bde1502628c05718a114ee28c806f00e601d44ed8a1b034214ea62ec4891445316e28b835518b3288c5e48a208b1f17ec2c74c5788ba29ba62ac51700fe2f24199899d068229a2610c0bf017625ca473c8e7184212b44774c538446264a628c03300c52ff65fe8256989f2f244f24c4d817e27ca625ca69185e29f2624c0c9188f011c0484c45828631022bac07500ae071461b82110aea17d42bf4c438a9617cc2a14c4180f200f40484c3f8a322274253889a8287016c28d81430313146c01e803f031130f61aa8a669877015c5104c39837e087a61bc1c503c530d606089f68fcf01e428b87e6986702e44fb4c31823e01b2617c517185914ee29d8027043d30b61e384389857145c1aa8c29948e2f245224c0180f63002613cbc914d9309606880d70a4e2772611c9e51792279a12cc2590145308647888ed096223a260fc0bf05922ffa29bc5590bde153a12cc55304b214dc2c54c1d8912273260dc07300ea277260cc07902e205cc0488045135914ce02a85329817015401a80b9024e2fe6031825581462fe429e42098a320b4415c41cb8a32072a0f9c519041207cc03c82550aba302c11b81cb8396087a605c2090a32301612e82b88077070c03a83430682299453d803b05aa00322aeca2d0a320afc0d2828d13a914ae16082b884ab15740c681f3041208cc5208075046a293c11f81a9150e2fcc0d289d500aa281c05f80a30a9614ac2c2822104aa281c0f98209046a302a3bac05900d915760f98209046a14be28c85f883e707cc0558c1083e7269c1048775140e02d4038855d148208ec60881a9034a068454389d513de05d4297812703e514be02a8bf3180a14bc051824503ce28b20f9c1f3131515764d382090eea281c05a8c0500e2088428c8517045e087c50c8027005600e429389ef02ea02142a1852b0aba306415d81a9034a0cd454389d514f6035c1fc815e9833082412e87758a3208e411e856380fa158a2d3c23d0ac7072410f420d8a2e1dd2104c20d182a290403a8a07180a304405480ab035206940d08a8713aa27bc5f981290c7a035c10480b5017203044d3898b150200f404a833706820d0c53d8a6507f20b540af83250ac6177c2d3420981ae015403a85190a2e14bc05182070412227c0ae888f0aba109c2958569037114be06b80550a5d305e03a823f059202fc603c1b701462fe42b44143830a050c0364bf78a32145c31fc07b02d518f65fb817500f2269a299c0d7014614be2a5854d0a9e14ac29785330ad2157c2ac81b902be109408a4527834214ea106c5271822145c31f863d180e305452080a9035206940d08a8713aa27bc06b820d17e11dd65e48a708a4f1dd429384910ffd305628c8c1380fa086a3f3c34106651dd6608851b0a2e13bc27380a9015606a40d281a1150e27bc503842b084e0fe45fb8a7b17920ccc1e987750fce061c1a0844c9823146415f4c0f8af6303605185370aa5302e1648a4e9803146428b8c009813146410d4c07940e30160c685190a2e063c0c889ef13aa300e03d8c0181c605ba5ffc25517fb028c5fdc58517f317cc2a547778a2e030c12a85850a56152c051834d17e114d60fa82d0841b27bc5038bf717e601cc28d85190a2e0fe43f887c7041a1ddc0af8187030a157c2b18045012a14bc29a83370a9a169c19280a305aa0304532834315012fde0b8817302ea26ec4d38bf5808a02425f9c51706a62fc65388bc914f51fa628c80ad057d1f5e273850e8bf30b4415d453b8a32145c29cc07b02dd149e3eb85170fde1fec1548bf10a4e17e42ff853b0a7216bc2de8bf307aa0f9c1f983ed0fd21c5c3f08a0709fa0e1c1dd8121072d2fce273851097e3145c3f787fb09ce10ac3f483e70a211f5e28b87ef0ff61fcc21387d7150d2fbe20e83a88faf06a43eb82be97db0f942884beb8a020ee25f4c50907d614425f3c4ff0a492f9613b828497c703fc14247d783521f5c21b4be1882614723ebc4230fe60aa428c87fb09fe14942fc853b0b9e142428883d507d61c5c3eb8443088206c41af8779175a1f622f4c5e909c9170e2e185fb0ac92f7e23d8bdd8a0e143a2c9c5c70bae164a5edc5af17b317ec2e14bd788f614325eac3b917a716bc2dcc5fb0b7109ae13580ae97a30f645e7c38107292f36152821980fa072410c4bcb85b60cba5e4c07f05b60cd25e3cac317862b025e2c5730be61612152c51905492f0e1868ac6978309dc1414bbf80be0be25dec07f06690db61a6836c977710641a54bb98a32227a1e8c5070a210cbe03f832e87970f4427483ca976f0df40548434976b260c1fc8988975f01fc16c8bae9767017c16b82fa9763016417d4baf867a0cba5d6c4210a392eae20c851c82d317ec2fc40e981d205a25d4c4a90956028a5d3c1cb03c9) (ReplayFast.packedGroup 6 0x18a65fc031197d330622d84c4997f05d40424cbd948208bc50c4cab80ea01dc6324c91848e08fc52140879956068c0d080870516296a2a2c35514da2a1c157c467098902762448a76810f32ac04381a1031a02ac02985170a3202746488a1f13e6049c19e8cad197a286c604821f0442009c015816d066a05c45118077055e17d42a28085132a08c450e82c704862ffa157c54d0ad6028c15781b6997b021c656833d195627cc09381a1143e32440c6805300ea091c5fc4cad806200cc4ca8c77135d316602980370616019219ec51718b1027665580ab0a2e146463f8cad013a0d4c1ab834f17e6319426284c108ce32945338a6f13f629a4199833518aa049c19e84d5005200c45308a4502da0c2c1128171188d32ee1278a40997331fc26384db08ce28d452289fb14a6091c05d8cb7858e096a659c28b14a932b665581a1195a0a2c6594cb58a2e284c5e48a109967145c3f64cad98fe32ac0a9816b034232b42448caf851628c2656ccab034232b46578cb108ce0a2c5294cb18516297a657c0ad03ca13140e38a18995b01dc63f8cab0342063465784c500ee31fc2338a5313f632b451a4caf94be281c5208cad848e302a655c08702a605ac60089c318fe271429f89cd091232ac4ea453f8a2e14fa655c4c508ce272a654c43f06dd329623284c4987330e451e4ca386ae2fca60aca0509a6281a4f8c9fd179227ea04dc9f5045e27c2043c09b010d1fb652a8bc914a5021e0a9816b034230040298519137e272405c824b010e0b3c64e82c70fda196415986848fdb30044df81a113920b1c0d189d318f2063428c80a317fe152c11085f3181216144e2825b0416131c3f68878810f30040d189d318f206844e4824b137e02e40a9816b031a02ac02985170a32328c051854b0be6150c652898d006232a460a89a901be05b40b88087010a0cdc1108333181227344e2833b0912273c2e289d499533004652898d0062068c4e98c790342272412589bf017206340298ca317f1329e2a585f30a7a018a652cc010346274c63c81a11392092c4df80b9031a014c65180a30a9617cc29e8c77135200cc0998062994701d403889c5194308c44c64c798a2e0d4c4e6853f9792272a04dc1a10156014c28b8519051e31e44fc80b9024e018c29e853f0be617d42a585451942026c1208245148628c46048231043e08844cd8027010a05c40b64ca1834227e405c81a314b60634029851714a62f2452a8077193f0d4c0514c9d94860a3c4e34c9b977221d264cc519141a158c5174c97992e27ba117c1c9045d325e14b8a40846301e428c82310435325626984c09887310c0514c91817227ca641ca2f052e290a63fc07d039508be28c807d045e087260ac12318291916095864498bf0a5c0ae4c4780a602cc04280650a8f317c2a34c1f8bfa16462fb8590982b04cc4df4a0183420aea4e8c079018e08d462347ed9802068c26089d30a3e2752095c12b137e04f44b7412b825e04ac4b9464593a2280409389868b8b135426045b18bfa15d62fb85c48abb278460089c8840f17042eb860283a317dc2d8416b8a2e14640e881d3040e19142ae8c010fda290c4e4805513f206440b581a314b615d4518821f039600ac50f83350482295403b8353183d15d611f8c1514be131422d8575143e31ee2338a52982b0d5c63d416b98021fb44e489f90322015452186450a36145c28c816f02d6009c00d802901be062c60a8a3118ea297c63d835518fb0cd452a4c7b847e01d460f4c75815e130426280c918cf11f42704c158a32087a602c21f14611fb63f68bb985822ee464b47ed85961c6628c87188fa714643e587ff055a1f4a38ccbb910e915760e9820705961572322c07d00f208e4322455d83a6277c10389e10a3232541038bb913c1081e0e98c9118da277a0e9c1d103a631d40e8820703a6145c28c89d705720afc12e8267034a06a43f88c150ffa26f44f589dd025210ac213855d0e321fb43fa81ed07d2053a2aec9db048a15d422d84ad097e1572103c1d30a3230143ff41d383a6081c4f08c6704ba2ee2633c20713c2074c15987fe97730aac15988ee840f300416684e703a62ee447782b3040e27225dcc1d3055627242738207851a320450f41d389e214645dc87cb04ba21d463381d318020ac44e4828d0522287c40181e70505074e64b89e083a331f463a8c7d040e14640e881d318f631fa0e9c4f10a32079c4ec828303a6200a63fc9bd051a276a63ec1d11906278428c84f1192e21d463e89d9050631fc4014c9785622ee2641cbb909e2139c28c8c01059a21d415889c905220a344018a1f19060a0a103c1d10412081a0e9c1d3112d081e5dc8519059621d415882071485325616188749927096c26384bc992314640d085f8991f13f4214852498f7069415f4207859227e20e8cc7b040e074463a8c8d9802322e14689c8991329541aa8a5e981301ec60441d198ea139c50f81d11906283a0e8cc0118ea272403d822109e214640e88283043627e45188129044608a4521899b03da31dc0a589b304fe1c9a103cc7b044214644f08c15057e277460d81a5040e26f414689e10a320afc4eb81a913d606944de818d0572276c168826703ce07b426089d912e207cc1ab8c0a990f06fc10e4c85861600dc0334c8383d6143a640c1ef0a1d31fe0e982cd11c1)) (q (ReplayFast.packedGroup 6 0x91451888e71485313e04d84c10a7e06940558519143e091c1218a1b143a239e130821a813714fc0d2809b085f10bc126824f143d10be516824b14bd026e63c853f034a12cc043818d0156014c28c809b145a27bc5038a5f150e2fcc03980a30a9617cc29e842f1482087c0e48a1902763332217c08713de01cc0c6805317e6028c2a685f50afe157c0548517052e071410782210c7a05841fc8bf0813731e429f81a50966021c28b809b1452296c4f5842f147a0a5c47383550a91239e2178a3d038a021c4f58073031a014c28b80a30a9a17d42bf8215091215266138a76885f021c4f58073031a02b405580530a2e146410f802b037e0cd453b8355181e116c17d8a6c813731e429f81a50a2e026c1678549189e338421789f3143e288c50e851f11cd326616388d4885f10bc0d282cf0156145c28c81bf0382301410f8c990a3e27d451b88e7858e0fe446a442f86ae06340298073014615442ef85cb0a9617cc2c281a5059e303c217851f197e239c4fe83f9199d10be22d8357031a02b4055851914aa294c5188a4307f2087c10d802b04420bfc12b83b3095a10ba65fc51f11ce0b1c65f8cce91cf01cc1ab851711aa239c65fc3f9148d313e29f81a5059e0d5c043818d015614644ed89e113ae277c4ee851f058e087c34281bf11cd152629f81a501360b3c1ab8087031a01d42a489db13c2275c4ef81c5058e239a04dc35718f2021c28b809b02d6276c65f8c4f18dd32fe043818d015a02ac0298519043e08c401581bf131e01c4607845b05f6279204dc35718f214fc0d2818d015a02ac029851900e6028c2a585510be6177c29e85cb0a92338465f89f913fa27d404d851f07f2087c666842f004e047c1d98118997f0d5c63c818d00a601cc051854919c215442ef85cb0a9617cc29e85430a7e0694055851919ca147c67183f9146e086c1188221197e267a672c07301561464518821b0462088465f899a99c731e40c680a9015a13b4273842f085a0ecc21d843f19c628d451c82fd06fa135c2354ce3810e146c28b8231045e061c3d381b102ea33344c94ce18156145c66fc519062e0cd40158c63843e31922a4c35718f206340298073014615342fa85a50afe152c2f985430a7e069405585170a922f2466f83590fce27ec4ce817518c5337e28b853f034a0d5c0c6805300e6028c2a685f50afe16942a48bc913f612cc29f851b089a02ac28b81a506ae06340298073014615342fa857f0b4a15442ef85990a922f242a585f30a861464529851f052e0adc44a81b3087e318a2a4c07306ae337450f8c0514aa0fe4244854899bb146428f8297090a227a2cbc5170a32165c4fc4ca18912223a63cc53f034a12cc04385170a3202e405d80b3017a275c4fc8a03140e27dc4c889ff04621f9c4fa859793fa0a5c24483f9111d14fe259853b010e063405580530a3226f44e189d300e6165c63c853f138a087c0158cdd13aa093466f8c0f017602cc65089c699bf02b422d82fb1395337629d8087137a12cc4e980ab0a3214fc4e289c3043631e42cb8073031a014c26284c108b63374607824104c2271a607cc0f03c514fe29d84b313a631e44e18597010e26f4039818d00a6091429f89d5098a130422d81e30af617342a980a319bb02ec05e89c709aa273a29fc53b1386091425989d318f2165c04389bd00e60634029853f139a0fe424489bf0172028c2a685f50afe16942a4c21109420ca2259c53b034e06a44e489bf058a14ec0d389c30b2e021c4de80730352272412589bf0172063402985170a92078c22d84b3098a271c4ea89cb179227341aa80a30a9615342f985f50a8615fc66e89c5052e122410a44b38b2e021c4de8073137e02e44e4818d00a609441678719178a275425988e68b2f02ac28c81bf038a087c4e2454980a614ec0d381a91392021c4de89c3137e02e4039824b031a15ec2b985cd0be6154c2c28549193a0b3c12d8719098e2ea426089d48a93069c29d89bf0172021c4de8073138606a44e4824b031a014c2bd85cd0aa6028c2bb85ef0b2e16042a4851709da139c66e89c5038a0a5c15b8215096a275426284c109a6135423689cf17920d344e64cdd810e069c4de8073137e02e40558519043608c41108cbf1319336e28b835513e133662448a3091cf093402980bb0146152c2a785f30bde16142bb825b03c6131c252845b11cd2f1612084c50982116c26381e3178a096a29dc28d0a75335e10f89f499ab06a44fc4cd38bee179e2f384e499a30884107453b8a7627ca667c5170a320aac1588892998b145c28c88d5056621b229dc0870a3202e40938cc503520a344ed853b1452333c15c8cd1145a097419e818d0156146410d8a1b049214cc0b8817302ea26bc5fa899499a3099c2604ccf84123312666c053198533161468cc49997035c0398cc902b9095612a8068980b02ac28c81bf038a3012630c111010e06ac28b8ccb14ae3184528830914a629641e084470861332e1878ccd14a60f0452c4c61810e278406b8073024e02e40c680a900a6332c08a85570be6150c2b48ccf037210ec1bc8337068631844cd4ccf815202ac0b981751366266c02283430125332e05683b31996294a666c0ad060a294c5288ccb85ae0be2664c5170ac2157c2f785f50ab215ac08a8cc783720ecc21d8430998b0a2c50f4cc3806a) (q (ReplayFast.packedGroup 6 0x15ce0f5809b0982329415784c709aa29b44fd8a6f0ae629a2623c51714a6296c5e483f914a930f663283f91479308e518824914bd1f5666a87d5024e331c29f4c17824e14ae29581b69753014c4c6813b13a2330c4e04a89815202ac28d85170122025c00b8049066a0d1a50bc087013631fc60d820f0426070c50c8489196928160f784d893e327d40b989b093db27144c689c117ea23be0e18cd08a7f014c093811483cf014c0f381ef142e14fc50248ed813631fc04387c582d631bc4f7432b89120caa3d3c087013631fc4ee818d00a6069c4e2812719960aac0db47778a2e147c1fc87a6899f091c65d44af824e332a254c335146d07ae0f584a90412290a254c09b03d612a46158a4f055e2912254c09b18fe07ac5178247010e277c14b8c1b031a014c28b80a30a9a17d42af857f0b4a29145e48a4706460abc5278489067b084c25083268647091c14b80090016058c191821483d70cf404d84c508ce07ac4fd433d83d608244fc84a9013631fc10481eb010e146450389d713ea0b3c14b887509120cf2254c1eb04120b0c4fc433d8a2e27c212ccbc914ed07ae164833d0136130410482cf04b207ac63f84b3010e306c0c680530a2e146425784a913de290464b835710da21d411c8bff0eee0c8454087e714f512a6043809b18fe306c0c68053095112be043809b18fe306c0c6805314be12a65ff820b895212bc47741eb8982026c63f820b14be28c4265822314ba07ac507420b84a61c6412982210982026c63f8087031a02a402985170a32082c4368879094e27bc520863d0446089450c89a703d62a24267813b1502305c3f3832114f5082e2608087013631fc60d818d00a6325c1058ba90996152c51f81eb0be6282c29e853f8276330a12cc09b067a08241678c7f0a32096416488f110ee23b410582b31461096604d8c7f067a130410484b3059e021c0c680530592306c28c825911e221dc47684b5192e297a19ec09b18fe0cf429f820909b60b3c25987c503d608da4c9cc3d14e11f1609d87c48fab296c0d389c88f8b131c043809b18fe306c0c680530a3627b43e28993034e02040188187184608943ea89e1139231840ba8c468fab146416383570fa609643ea84b513dd308e28d80870102061c0d3809b18fe063402989dd146227140ba82c719963066159879693db014c01a80630a8217bc2c38257196e088c5184993813631fc043818d0152014c3e281a713da270450789d9132630645058297199527b60f5809a8f8b07ac50a453f867a021c04d8c7f1836063402984c5194a119c270853f04421f1411f82250276308c0d48a85134627b43f3853d14ee17cc2a28c398a96028a611c53f0f8a0894110809b194a13842628467184627b45374c238136329426285410bde161c65c4bf38fce29524f6c0a90156014c62c806314c200bc638899c8f8b026c3b9c4c508ce31fc51a453f813613142338c7f146a026c2628467067a021c3b981a90a7e27923b9c09b098a119c536453f847e026c65284e118fe1dcc11c87e7098a119c26380871836063402985170a320b3c29f82c7052e096443688750642299a3b9c51918da0b3c29f82c70f8a0acc3ea453f813614ee63d84c486af0b1c14b87c4867b026c63f80870a36145c19e834f06ae0d4c4f68bf318ca1314652846709c2299c53787e7175e31540c3823914c205d4112830b0ee50cf62638087013631fc60d818d00a6082419e84b39922090c518433d8146152c2f985850592096a04dc087031a014c259853f034a026c26084c7189e14ec4ed89f3143e28a419e80730172028c2a585f30b0a308c65b8a1c984714ec4f980b9010e276c0398c4f031a014c2598a29067a028c2a585f30b52026c26084c7192a13545158a250ae710fc188836e8a77313c04d84c508b612cc04380ab00a6146429d857313d6280c03980b91872318c52582c7178a06fc0e28c2298c71304262851709da139c64a84d508da29f45e4834d14ed30e60c680a30a9e17bc2bb80ab0a32303c61b8c389847087c51e4573989e026c262845b010e063405580530a2e14642b989d7017227b453f821f005606fc19a8c0f00ee279a53fcc1b13ba071460749ed8a2e0d4c6114573989e026c262845b09820634029851700e615cc4f68a7f181e0d4c4f84a7f817602f44fb84d513fd27b60558519037e071466b457380e614ec627809b098a116c260818d0156014c28b84ed09ce146405c89ed08e211b45e48573037e001c00181c5043e31941a983f90146152c2a685510be617d42ef853d0abe172c031816302be0acc0d8842c8ae7131c60781e3069e0d4c2b98a730be613542c28cb7148d27b605c80730a76313c04d84c508b613040c6805313da0704607834f18c6325426a8a7e93db02e4039853b189e026c26084c7096606340298cbf18c627b45fdc0a3058e2fec12d4c63898a02ac28c8353149a0b1c5e281bf038a318a4f6c087013627b425184c119c2338a4f6c9df192a27b2671cc1513ed338604d84c5096632fc526ca4d08c6291265fc4c1098a146c28b84ed09ce146464a84d508da285c2268a7f179208bc21f8a79147e0fe463cc297111514ee627809b098a116c29f81a5096614ec0c680530aba27e46028a5b00e602e460787ed8a2e0d4c3f64c4f8136130429f81a501561464627824b0482) (ReplayFast.packedGroup 6 0xcac00280648a6727244e6852b86460caa25bca53052e16aa255c26d0352069c2cb4069813609b40d48531034e31fc1578a350426294c14b806884db00ec043809b18fe306c0c6851904da14cc29881a503e609244fa89c5184a049c255815f0abe17d42b5852a8957026c63f853304da14c40f9824913ea06944e2812703d631942a2803b010e306c05480ab00a6145c28c817113e205d44cb89d1008a2fd45058093006a0cdc031853d0be6168c19484ab096e0ae413189588a6709b404d81eb0a8a00ec0438c7f183606340298517014615342fa855f0b4a166c0d281f30a66057c00480d7139627145e489b48a67021c04d8c7f1836063402980a30a9a17d42d2803b03d6145c31e8533179226a400480d7136b0cac4e649a98a2e14cc5e481eb0c7a021c04d8c7f1836063402980a30a9e17bc2ac854d0bea169401d89b5137e27f4096832b022a0ecc4d449b58a2e2f240b88087013631fc60d818d00a6028c2a785ef0ab215342fa85a50a9617cc29e803b03d605d45d4853f076626a4195899f13a2302c50949a9815a0b4c17c453382e207ac043809b18fe306c0c689fb139605d4299463d82e2021c04d8c7f183606344fa89c502ea265c4e88c0b1415166e2a885df0b9615342fa85a50afe157c60d818d0152145c2cd816102be00242d6829714a6297c5e4832b14a916b62a885df0b9615342fa85a5146231944fa8a3d14820c9428f8337085a10ec21f83791471166e0c680a90156145c0b885550ae6166c52989f9179205cc0ba8a551366266c244804506520cdc049459b8a2e146414b85ab1126223c5e4809d8a3e02722b9ca0714be18f414b822102c6001c10745558a2e28c44fa8a3d1482147c21681b3059a2352136c09b03d615140438c7f18360634029857304da16b40d2859b0a621554051433d852e079e24483230679070e4e983f91399056e54383f917e100ee04d818d0a2e079c0d481a7007614c40ad87d504262f241578c89052e23bc25781c291df27541aa89cc895f014c2574213834e06a4043809b18fe306c0c6805313f6272c10980d7024e33223eacc7f146a0abc2a045318a62091c12487a794a60abc52f453198fe28c451a82af099d056e01d81e7034e06a4043809b18fe306c0c680530a2e028c2a685f50abe15fc1098bc9055e0c9c0ad815d000e035c10a8c1d13a9056e0f3803b064e153c2f785590a9617cc2b481a90846063428b815b052e1f52193c54b0be615a40d4809b18fe28c43d389f48427272c51a8a5301ae317a01dc1e7034e055c19380a100d200ec0e1ccdb140d00ee04d8c7f0a8202840aa815702e207ac0438c1b031a02a4056805302e605d401d835106aa31544e689b7133e299c4e88bf51426088401a81c3041e16042f785310ab2003429f82d307660be201dc175014205540ab851917e218f44d3834d06420c641108235150222041098a19007616042f785308a8331941aa8a4080d307ac043809b18fe306c02984c1194a0abc26a8a6f13f6272c51a8a690622049c2d585810bde01a2193c1e7034e06a404d8c7f0a820c9c242c4cf18450c9e0f381a9034e15040ab817103d6021c04d8c7f1836063405480ab00a6145c051854b0a9a153c2f985f50bde14f42b4855f0afe16942ac85970b562f242428a0719aa27f41918489064e084c19b80830442025c4c8448582aa055c0b881a7035207ac043809b18fe306c0c6851702e605d447781270a7e0ecc218843b037a26a42428127010e026c63f8c1b00a608545dc800318c201924d4ca5f17e2121c5dc48ef935226344e889ec8b5705c44fd817302ea26d44ce89d117ea23bc5084597813631fc65789c48a8305c40f58087013631fc60d818d055e27ec4e58a3514a605d41238533933a27446058a1083cf07ac043809b18fe306c0c680530a3230f42a281e7035609b40f982490146152c2f985690a8214cc4e98c17140514ce2a0809b18fe30f404381e7035609b40f9824903d6151460d818d0a2e0fe42cb8bc913fa14cc4e64597810e026c63f8c1b031a27ec4e58533824e14ca2a0c087013631fc60d81eb0a8a06340298c3d03ce06ac13681f30492028c2a685f50afe145c0b881570a8226e4536454182ae05c4043809b18fe306c0f58545031a014c61e81e7035609b40f982490146153c2f785590a9a17d42bf851707f215045e489fd02e605d44db899f13a22fd41108a168a830fe40aa8157031a146c28c89fb1396299c29f817518aa10942158359089a2252136c1eb0136151402984c1194a0abc2b984d513f6272c53785ab14d2049c2f7831100d3150403441e7813607ac2a28c7f187a021c60d818d00a6145c0d28c47052e091c05185970a9615342f985f50b52157c2bf857302ba0004003820f042a08840f38a6d150e2f2404e41e7810e026c63f8c1b031a014c05185530b9a17842a885df0b32152c2f9853d03d602a428c83f917e2147c15b82c104da079c2638067097611d444c45458a2e313c6518a6d0a8a0962627c4c1055e1354536834f14d1165e0b8809b18fe30f40d28c47048e0a5c0438c1b031a014c28b80a30a9615342a885f30bea177c2d4857f0b3215cc2cb8a6d150e26e65018bc902e605d453b89b9134612245fa82210425165e6238247052e145c1fc8bf10a3e0adc16289fb1792165a5f8c51717e1)))) (q (q (ReplayFast.packedGroup 6 0x268c11081bf006205562b58085063a0554006406982b200ec2a285870c7a083412480b9016602f403489ed041109262c381590a8a18f410682490412311a124c159194601cc0cc85870a8a18f410681f30492014c051854b0be615a401d85190b460adc4dc803b0b46145c5e4851b0a32285c25742b78076168c03981990492014c051854b0be615a428c8157056e295c15d89ed058227c215bc0530146152c2f985690a2e2f244d44253894a243a106c19900e60a5c02e807f0076083405880ae841b091c10285171792328c01d80530a32028c2a885df0b3211a4106851f056e19a444f87e70b3608e445087cd04a6291244fc2c3149119a628c851717920d6426e88a1099a2912234cca300a6028c2a985cd0bc2145c5e4803b0a32168c106851f113e11a42528a05114111a625d84c708d118f62a2803b0cd202e405d80bd0c7a27b62d189fe8cd319a428b8545179227b41048a5293db056465180730332161c33481f30492014c051854b0be615a428b8545179200ec28d85190b4627b450b8a13095f27ec22684ae942701cc0cc824900a6028c0ab8a12942f145c5e4803b0a32109c52982bb058227ec09d81bc9427152c2f98569135300ec4d48a0b887e27ea4f8c13b036d168e03f85170b4527b601d851913730afc52b49a98a32294c15d82c1037627ea334c1590a8a161c14b89a90a3e146444f84e70a2e2f24276846f113a1294450803b0b36137428f8519113e139c28b8bc909da11bc44e84a5114219a403f803b0a360ccc19a80af0b360b64063834a936b32a44f949a9851228b22d1c0cf0b460cd23d9c4a7095a30fc0ab87b283e707cc52f463d896e1f9c52445878a2e151403f8519187a087c01583348ad700c404445458b0e05641fc8a7b0076146431e856b146e146414b851f0cda19a405780cf0a8911a628c889f09da139c45081ef094a11a444e463d82b20fe453d8ca3033201cc12680bb0166291c118899e8b0f0fe453980bd02b229ec651819900e600ec28c824d146e15ac53d82970a3e29cc28d8519089a27f4257c43f112912a6254820e849b014c28c807d0396087c511801d005606fc1268c0f08b60bec533426d8512288a0acc51704da309c0ac423f80fe145c19a801f095e13020acc63d04da29dc0ac80730076130426a8a4b095628f42c3823f0176131422d805314da0abc51481c5186e303c2bb83210bde160410a463d84da29f431e8a3d0b0e09b453b803b0a32165c262845b069a02f40398053048e028c2a785ef0aee29b41578c37145118f626084c50076146403e821b043e0074057826518cd161e0c78a02896f02ec0598998844f089c10744a9892a0852136c3f90076014c28c826d096e130426284c709aa116c255859b14aa28dc52382bb017608fc160825b0b0e17bc2bb84a88b37145c31e44b784da00ec28d8517096e01fc5e48333066a007c16c80af0b360d2a25bc26d096d23b621f86628b5700ec608426d87f2056401d851704da130426a84ab0b5618dc31ec07f066a007c25746378076130426a84ab0a8a18dc057805d00be31aa31bca470a3218da2d5c3f918c912ae28c807d043e0074255426d8076146c28b826d00fe0ccc19a801f0b5509b613683f90386299c157828f144509b61fc81590076146402d826d0982135425584af146e291c2a280af0c6f01e44cf8239044a18da2a2ca47146e0aa428c80c913fa0b3c1abc99f047208941ab44af8a2e01fc2a283328957146403e821b043e02bc0e484aa84db016c01d851b0a2e09b412384af00fe0ccc19a85ab815e0b641a580c718e912be1fc819900e6014c53980bd069e028c2a785ef0aee131422d84a994ce0abc61b8a2284db0fe40cc807304da0c9c632426d8a3228dc03e81cb043e06fc136415982b212a401d85190b2e146414b84af147a15ce00e8019043d12a6254803b0a2e13042b9807f06660cd41ba85a3803e02ba254c57300fe145c199851b066a0b641a5801f179212a401d80af0b37031c6238c6d148915ce25484b787f215ca254c3f90a2e146414b84b7003a006400f821f0951165e15f8a5a895f01cc01d8519052e28f403e81cb04360c9c10f8a2914ee06fc0e4824b0b2e12bc53e459780a602f41a682128ae700ec28c856b857e29522a2c375015d12de1fc815900e600ec28c8297187a01f40e5821b043e06fc0e4832704da12be26080af09aa12ae064823c864f146403e821f0056145c19a426d80a629cc51180bd069e092c109c4c503d7116c607409b89da139c03e81cb09821314268846c810f13041578a4509aa29a2034ca5b14ae266c1fc8bf2807700ec05d80b90136139c64089f68077026c0438517007627945e482af11d901964ea8a5f01ae0a5c0b1403b8076021c04d8c7f1836063402985170a3209b40d481a70a6201a40328213179207ac193855f0bea153405188ef19120a5c449888f095e12d4503432782be058406b8297139107ae04d81a90a62021c63f8c1b031a014c2a0832701450196034826d034e06a401d85170a3212ac0328127179223bc64482971126223c25a8cb0824f29c44fd899306a205d462a406582e212ac034809b04da06a429881a7007607ac0438c7f1836063405480530a2e028c2a5854d0be617d429e855f0afe16942b984b7179214cc06b8163052e27e452a8c61024e) (q (ReplayFast.packedGroup 6 0x14c0028066841b0a5c43d408186b2146c22680690a2e14645438a07095e10fc63c40698076020403480b1017202cc4fc899100f21662034c03b0a3201a42fc8069041a31fc040851714a6290c5e482af096632243f440698076146415f8251041a0954043803b0a2e01a421a83190102322445045838ad206f2106c5ab041a128c040851714a622045e48c88841b145c034803b086a10e404081f3041a160c297c03b0a5d160e03480810a2e00ec21c843504aa083421d83b300e6018450f8a5314861ecc4fc8bc9185e0adc634812b031e29544e48a310fd20c8406b81c50a7e155c2ad85f30bbe15a42c181b902ae085212ac03b0a320afc04082550b0e07cc1a888a18a621fa22c3c03b0a320abc2c342558076020412a81f306a23044440c42f0fd301a428b803b08720ecc040807300a614de5298c2f0782272452c80d7032a04bc0518537022909561ac80690f9a095426084c509c211c42318a4d0482288212ac0810a2e16ac529825517920d3452a425580d2145c01d8439010201cc0298a53185e0f044e48a59032a04bc18782548f9b0d6428b803b086a10e428d815902a91ece52b844714b11e2e28c818f057e27e23b8c0c70951199628b8bbc8b331fa40574587857e294a040c0690076020405880b90166264403c84a913f627cc617850d851e26fa254c05d015d0dce4fa82311321079e4d082311471055627684e70b0d0206034803b0a2e14640aa8205048e0a5c0f3831700fe2f24199843506e612a418c8a450afa315428688a1010208945f884b504721f322bec35906a2165c5f844a980fe145c034833505b22f24530803b086a007c102807302a6146c28c8a210b3211b452284a918aa0204112823913f6061c0ba87708953071401b8053060a019c29e85f30afa12a22ccc07f0a2e0ccc5e4831702a6146c27684e70a322fc4237835118aa29a40408371024e061c3c587b30f19165e2cb84c08ac30a2451243738a2e01a401d81e7086a10ec03f833505b20ccc19b8bc902aa091c0cb807300a6028c2a585f30a8616a45308037063229141b98c55044a02221b9c30506d10c6603f8517066a0b6400f83330b4602bc0638bba83cf055414b819700d201cc01d80530a2e10e421a83b30876079c533805f185e0f044e68a7501ae04bc08a85570ab217cc2f785690ac205744fe81bd02ea0b1c4cf8a4700f214b20f3c06902aa079c28b803b086a0a5c28c8355069a0c6419088810cca199c2cc850d15020dcc057450d810e094428645998a32199c332803b135211b42cc89b9851e28b24d4c2a90a322ee4167887491430aa428c8a4513f60b3c44fc2c710e9143626084c506e229a423184e088db13b427384c1098a14b423641e782aa091c0cb806900e600ec0298517014615342a785f50bde157c2bf85a50ab214340f38a67185e273421c80d707660f0408a812f14e914360aa824700e6065c02980a30a9e17bc2ac854b0be616a42c282a900d200ec33484650ae214341478a67185e2732232c517007610d421d84c1098a0dbc2328cb88cd3145c01d84390766014c53885990782035c08a812f15050dbe1288087055e130426384d306de0c44537450d8a2e01a401d8435087605541238073032e014c051854f0bde15642a685f50afe152c2f985a9052e108c2738571038a085418f828f0b32166c25e84c706da18f422384d10a1918f662589ce8b37014c0f5459994e230bc4ea421380a6084a0f3c297048e065c03981e68b2f131423284e08b0f1304262846d89a611b20aac1550a2e01fc66f4541862e31920aac069007611a42c3815513261504617807d039623bc0eac28f18b505562c3824f032e01a4039803b00a6145c051854f0bde15640aa8c7f146a30bc4e2843901ae0ecc1e08115025e28ea0aac587049e065c034831d02aa01a40cb807303a915c601d80530a2e288461789c30872035c1d983c1022a04bc51341d5849e014c051807d0076146c28b85190436087c11081bf0392075421c8435095605620eac54b0be616142b8824f148a284401a81d5092e095a0aac07d00e6014c05180690076146411782310436087c110801d037e14b40aa8a668a5b146c28b8439086a02bc1e080cf08a105562a685f50a5a152c2f9854300e6014c508899d006a055218ec03b143628d4617831c8b0f01a42348a4100fa072c516803b0ad729c46178545851e2752257c54b0be614f4520807d039628b401d8519197a333410f811f003a009c147811713a911a63b9803b0492132425784690137299c51a834d013629a2264c24304962872257c03b0492065c03980530146153c2f7857708d2078e66081e288d330bc15b833d94360c7614789c4856f13042628463095613820f1c0530a32288451a807d043e06fc0f142498a2e10e421a820d8a3613b427384c1098a1354269846d02b30f04228406980d2145c613806902b202e4501415980d229dc01d85190b2e05640348a8706aa01cc0298197049e028c2a685f50abe15fc2d2820d18fe0cf451e420d82b201a4543835500e6065c029824f014615342fa857f1452083451e8489052e071410a420d80d20564543835500e6065c029824f0146083452584c9045b01f4127851917fa088410e81c9045a2852106c07d0a9a17d4296854b0be6150c034807300a61464118821b043e) (ReplayFast.packedGroup 6 0xd6404080d909ba01a40a985170a320ccc1138bf11482325c1918369049b22441b08324844f145c266851f12b1083627684e714e211bc22341cb86b2020406c84dd00d2145c5218a45149e093403e81cb143a0ce4525851f041a089a19cc03b0a2e10e41e38c9c844f065c0398053049e028c2a985cd0bc215442ef85cb00d2147c21684bb06ca12ba106c957094a256206cc03b0a320afc1ac80810b2e00ec28b80d9032e06540ac8a5303c730b44e440d986b2036404080730076078c5298a1f056e09041068a3083c70d6406c806900e6014c12180a30a9a17d42af857f03c60a5c0b18007044d078e040835909821384039805301b2090c051854f0bde15dc0f18a350672017c231830505f60b5c51941e380760adc0f140db898e333c12d40d98946020403480730076014c28b8519148629140cb8bc9056e291c1578a2f1906287426481c5111e224c2cd80a3091612f4446854d09c213ec2fa847108be157c2ec81630bee036c06c85e6888f133404e436980d2145c28c887a867301cc02980a30a9a17d42af854b0be6161429e8069143628c42fc806708b6000425e8163098e0aac12d431994aa12244aa425180d201cc02981630002019a126c5170a32320c527888f112606662538890813b145c4ac895509622542043ca4306de293a040c0690076145c128809d00ba31fc04081990faa021c651824d03e60d540dc80cf015e1b7c25a86d8849b328c034803b0a2e14641998297024e198429641b98a2e29f453983190869066628b8351069a22045f88435055e0c6453340818076066401d8519057e020404e8c7f00ba094403480730076014c04385310146153c2f7855903720ce41b4824c8373295c0f980cf0b4606e21b4c5170a320da2126c517148228c451c851f019e09321b7c5170a320a5c28f889286d30a5c44986610a3e02bc0678a80810300ec0cc803b0a320afc04041d5887e1b3a040c09d00ba01a4039803b00a6145c29880a30a96153c2f985ef0b0a16a42ac808103aa0ce40f98a5b14a62f24296812b14a90ce663f805d00d200ec28b8519066610e421a8669063204bc14b888f0cc212242968a66825f0ecc0298a35078e0f044e28a3b01ae04bc08a43338a2e14645368a3d150e2f2414b8ca114ed0756157846514d902060398053013a14c4051854d0bea16942a585f30b5231fc0348517066602040ea4333813a0abc505836e810315442ef85cb0846027463f80690a2e1464040851f112610b414b843f13e9096619d869e8427145c28c8893111610a444241d59462294c0f98bc914aa122419c83288333065c3c54159832e066452d409d8076146415f8159013a295c06780690076145c2e281f314a6017c5e481b994aa04f6057812b8a2e01f466c86d8813b0564034803b0a2e065c04e813d087210d4124843b024e2f2461783c111de333c0ea80610cd22a0c2ab812b140e17cc2c141278a2e00ec21a806902a6146c4c98a690fce2ebc223818714c2049c53583090f3104f628b813d19462a1c1aa82590b3104f628b815509822f2426a8a7d06a629ca04ec19700e600ec029809d049210bc051854f0bde15642b8809d02b2065c0398053007601a4124842f0146152c2f985690a7a145c21a843b08460184147863d088e04f461789bf0c8a333c0de413d93f629ac09e81b9199a05c40ba8a1113a2267204ec19702b201a4039803b0a2e084c04e8a29144a28b428f80cf0db6093636f80ae813b065c0398159042610bc03485170a320ccc5e48369049a0a5c447809d1125093628b8bc900be065c039803b0b0e14dc1268c648b0f29f451e80cf05a514de02f80690076145c28f86df015e054c28d80cf018e079c4ff818702ea1dda257c51711fd0da60cb807300a6028c2a685f50b4a15fc2af80690a2e146454084af17e2033c14b81c506460c943308161041e0cdc04181710442025c4d3433380d200ec2cc421380760554260805f09aa1fa45128a39049608360e2821283d7121c447415983d605641a8834d0f9a2fc20acc15903d601cc01d80530a2e10e43e683b3085e14da0acc1eb007605641a8834d04922fc20acc1eb06b200ec28d8517087210d4124842f02b20832169c07d015d083628b803b08720924039819700a6028c2a685f50b4a152c2f985a90a7a10d421d8a2114e20a3c4e583c314d60c3c1b48337041a299c12ac07f06650836034807304aa0cec195899d046228d20f5c06900e6014c28b8881041a296c50f8a530332017c5e48a55114210bc0f980a30a9a17d42d2858705a6002c0f582fa914300ec26084c509a61fa422d8a5d14620c4412285f89103145c1a7834d0a9108360cb806900e6014c106842f014615442ef85cb051228a4516851f085a10fc4f945998a2e13b4273851914da29c4237851f12a6224c4ab86db094a0a5c4ac87e914690836034803b0a2e14640aa84c1098a017c5e484c709a6116c3f48599110228ac50d8311041922060cb806900e600ec02985170a32092c051854d0bea16942fc831114f228fc192833b052e269433080c7015d17e602980a30a9617cc29e80670006303a2ccc19700e6014c2cc8a2914560c4450d85f9048e028a3f4c51900fa086c132c265015d17e62a585f30b5226d22ccc00b032e01cc029824b181d161e195832514620cec118899a84ab))) (q (ReplayFast.packedGroup 6 0x91c03a80010076014c23680051102028c2a585f30b5202845118a79062217e2050c4d3098e171404f84a3000205ac18f836d06d60c44542843f1829027e05c80bd13fd020601980698246018a003c5c5000200ec28d85170a32001c63f89dd00cb01ec5fb816f01be12a4005c0c70315001e00380010076055426284c100be116c23187e918ca28e44ee8a1b147e01dc1a6807b04960c4429680050bf1001e05980bd03cd00160cd819d13a630044f540018b56019401d8069000202ec05980bd000a001c05885170016266c0f980790fce295424486d5015d002e28b803b000202c428c806900ca0a5c330800a80cb000405d8c33000202cc05c8372800f145c28c8a4914ae2a040f3829706de223c24481b8800b00ec00285c5000202f405d800714860a5c28c80690a2e02c425b8079001719740574005800202f405d84e7149232042b08a56800302042978001010201a428b8519001601940438005052e223c44984b5059e281c163886c800b00040328ca3000a145c6448a5b1792049a032c00b000204ac032805d055e294c260803b047e01a428b8519052e18dc4478661063602bc1ba887e80cb002c000809f014200ec02980610a2e058c3f68a1f14b6294c21c89f9078e0f041d989c90c8a035c29f85570ab617cc2ef853d0af2018c61b803708b601920b1c0690102036a095c001000a020401d851714ae165c5128a69179229cc1a9828f0c79036e16780d9999e3312005c001000a020403485170016328c043809b06aa035409382cf19b62f2404b8a5481ab145c2a4409b83e60b3c5038097858e3312043cc2b149d002e00080810076002c5188c65062e0d4c2348a3c80170c9c15b809a800f07ac5244001810214bc0438005010201a4039803b00a6145c104800118fe12cc051854d0bea157c2bf85a501b2036c0038a5703e6294c5e48a550256122419583290012002c19b815f042205c411082251336032404b40078966082403985170a320a5c447866102c605840cc800701aa035c0b8820f044208941118c55039614cc1b78489066630bc53341cb9376269c50c804b0395066628c85171126223c26e81991501036e06c820900e6014c0438081000231fc25980a30a9617cc2c28069148228c4259851705960b0c46888d5094e096a06cc20900e6014c0438081000231fc25980a30a9a17d42bf855f0ee614ec02e808100d201cc01d85170a320a5c3308163000e083c1128597015e0324157899c80030824043806900e6014c28b80db085e028c2a5854d0a9e17cc2fa85ef0a7a16142af857f0b4a15dc06c800114a6287c0f98bc914aa30dc195845b05aa01965d98a50800301a4002842f041201cc28b8519052e223c0b18007041e089462a800118ba28b2000c20900e601a414b81630002034428c85170cba224c01d8053186e018c126811f022e019206cc005010200ec06c8a57095628c206cc20901b610bc06c820c849b145c28c84b1095a0c64447420d81b6021c04080690a2e290418e83330a3e0b3c64c89f481b301f4043851901b1072e064809081b3036410d40db841202040398053041a3244051854b0be614f406d81cb14a6287c0e2859b097a2ecc2688a51190a29720e5c07300a6028c2a685f50afe157c04380690a2e146414b88930cc2058c0b0800702e2083c11082250446072c02980a30a9617cc2c2859b0562324a06dc005041201cc0298081041a3244051854b0be616140438069144a295c0e2859b01b612f2106c081007608345298227856e28c2106c209010e01a403980530486028c2a585f30b0a036c2604209832e063c4fc41cb932a312450440d984420da2043c087010214ba043c00501022924034807300a6290c0cb81cb149e093c051854d0bea157c2bf85a5148a03640438c7f0a5628ba043c0690076287419c8a4b010e07ae2558a2e83970204034803b0a2e146452280d9056e28bc64181ea800b020401d8517000a0d34440857d0b56072c5e48c2f14aa078e0978a2283970d3403485170a32294c533807f066a0c9c2a082d9052e2984182887a825f0a3c4e640d98a2e30a2002c08104120d6404080d909ba01a4039803b00a6145c28c81cb000a31fc2428251032e028c2a785ef0ab2078c266822711220ccc14b812f0871078e06c800518fe1214039805300d20d6404084dd039609440cb80a30a9a17d42d2857f0abe152c2f9853d02a6145c28c824c800b072c1ac808101b21374034803b0a2e08340028197032a078c0ac400581b210bc0e5835901021374034807300a6146400281f3143e0944266844700fa116c5fe8c0f0442321a002c0d9085e01cc02980a30a9617cc2c281cb06b2020426e80690a2e146400284cd12b2224418cc2ad04b5001618c807d01b210bc03980530146152c2f9853d00d20d6404084dd0396083402f8bf1145a0014033830f060a2a0c53282d705f20f142a2400580e6014c051854d0bea16942af8069005e00140008031064a057c1b489a7066e05c4110809886330364217807300a6028c2a785ef0ab215342fa85a50afe157c28b806906b2020426e81cb041a2f2401d8361087215c4334831d078e0a3c29942518a2e07cc5298a31099a2f2418c424d97e2290464b8323049a09421b4c07300a601a46678bfe86c301cc02980a30a9a17d42d2857f0abe) (q (ReplayFast.packedGroup 6 0x2844c64087800a1304055851911ce00140d385c500e600cc06880d51452071404340d587f20b3406c408780ae069c262845b0b8a06346318a03010e29f2068c51b089a145c28c8a3913ea30f451e843f128a0acc44540bb8a32268c5018a7d014305d419d87868113146c22680010a2e14645da8989130a25cc21f888a800f001c529401d851a287a003ca6703d6000e00281a7059a000c06c400580021464002807d043e007400380d112e1001e28c800500fa087c00e8001000e03444be4007800a01f428c821f003a022429682cd000d022628c800500fa087c00e822f0462086c11080a100e6065c0688993187600044c180bb0111034606580ae8177033c05740b980022602050c0050a3201f410f801d0fd21302044c00112ee26144ba896b049600e419d80b70013310c0444005801200143e28197032a05644e48c2f14a5001605c89e10336001405089bc8173065c0ca81591392028661781548013002405c8289014102e66458a1e81630ac43c240a18516270a04fc00112ee0a3c4b740818396279a004c00901021f140508c2f013e032c02d80b114aa311c09e81f2816330bc3e280b10172337406a40b9852e032c02d85190912199c05740b1852e30bc065805b0a2e14640ad8661015d028604f8a5314ce0a5c27384ed08de14640fc8a710912226c62b8a20813f000428b851912fa260c4c582970912223c5da809b985e2602040c5c500b6000428d808102d6279c4b889e913ae032c0aa80af185e01e4058844d13d60d2418f843f0d4502062e280090066306c0aa84c5185e116c0408a2914ee280c53e8057038a0d34043c0c1181d02062e2851b185e113402d80010a3202045da8c4707f2032c14b8a7313fa23b405740818b8a146c617844d00b6000428b8081052e25f452b89f9019610fc36780ae8103171402d80010a2e1464330888b042602bc1e280cb130e10f44c2406994e603044fe403b94ae03044fc4009946e00ec52083551436015c00089790196277402d8033183627d400480a3016a265c03c80ae801300246178a34801315442ef85cb0a9a17d42af8a4106aa00044bc80cb147a0fe42aa815f001216b201dc5c5147200044bc80cb13ba28dc02d851b0a2e27d412480af089a28f41fc81d4806700cc1238245143d00ce0508a30800f0364136800387f20a2451440018b56000401d85170a32000c4f0807b02de00a463e8001000605ac003802f943e31fc51884890f4d002e0298bf8800f0004001855d000e06444fc4007800e000c52180010aba278428b851900f600ec0b780df1366048c05c8c510a7a17cc2ab854b048201dc0688053014604541a983b30872296a001c0030a2e2f2403f8001007614640054003800205ac0dc800318fe04ac600809f0372000c63f812b0a2e146403d803b02de037c00380b9180200040b581e7099e014c030802f17e2299c4e689b7146e00cc091807500d2028c65184b514ee10e41678cdb07820b1c0a6874080d3014c653402f8372000c63f812b0a2e146403d803b02de037c00380b9180200040b581e7099e014c030807700ca00bc051899306a60d5419089bb150e048c21c83c1059e281c0a682c70e6d00be000816b18fe0194029854b0be614f40178489010226c2017c54b0be614f402980811375000e0dc8007085e00bc600819d000e06e4217802f1802078c0dc842f000e00bc000816b0176000c04383550642026a001cc0900ee145c28c807b007605bc06f80b91802014c051854b0be614f40938133000632b44e18069135d000e03b80530146152c2f985850a860884000816b04ae2ffc2528ccf181e0c7c00181c1051e02244e08233131904ce4e3828f143902ee6008199024d00be000803b13de04ac4ef89e713ca276c03b8355005e066c0028c2f137900be05d800100a6028c2a585f30a7a00bc14789bc805f02ec000802f01ba26ac628813313ad00be02f807d0002014c1028ccd00c627640178037039200b416b89e2840b00ec02f811f022d019603289d483cf291c5178489149d06e600380010076145c28c81e700ba165c15789e500f62fdc0b780af01be06e20f3c00703ce01ec600803b17ee145c28c816f0036037c01d84c5098202bc0dc84e108c607ae510828f139506e628d81b883cf00044f380010076279415b81cb93ba121c0b541b98192062a0cec19b032626fa05cc0b9017627da0b1cc91096628ba003c0010076145c28c800700fe2f24005c33513ca00a40b74007800e00ec005816283333004000816b09120cf20b1c001007614644f2812b00be01f410d825f015d002e28d85170a32002a095c0010f89049e4dc89d4813f066c4ea89cd00cb12244e24007800200ec28d85170a32027c2e280010076146c28b851900ca001c2e280010162049c260803b04d212a2093c4c1000e00ec0aa805f04d60362058c51b0a2e01ec03c807f131e0d2412c89e68143092c50d4007800200ec28d85170a32001c04fc00b13c1001e2e280010076146c28b8519000e01964f4800b80f62fdc0b7801b01be002c0574007800200ec28d85170a32001c157806513c9001e2e2809f098a116c0038247040a00040b580530a36145c28c81551792028403d807913b6279c1a4834d063e196c35782b514fd028628b85c5013e05545e4805f0982134c262845b000e) (ReplayFast.packedGroup 6 0xabc4c040058006000404380030002001c0024097879e10c2003c003012e07b4000898b000231fc4bc82cd000d025e00182af03da02e2043c1ed12f900160f68982800700144ed805713ce01dc00189e10992277c0b58519059e275c0c982c7017e021c3e289ef00fa0d54051854b0be616145ff8cb70442129410e81bf181d021e4f089db02d6021c044c321012d021e03b8087017e064c02b8bfa800b001450f80031486090402b80730a2e27e40c780bf011207cc64480a30a9617cc2b4858501360b2412d84c7099a295c5db843b0f6604fc0de409b93f2063c0398a43017e287c02b82411912028c2a585f30b0a07cc1678a55000225f428b8a5b07f2026c0fb8a0f03820b24607825b094a234204dc1f3148613b427384db08d62974265809c8113290c4fc8a1f0592294c04481c5180a089a044c0bf00ae2f12043c4c7098101a643b82b311e1001e28c829701a90016034800309920b3c00280071446291c4fe8057058e02fc04d8a77034e04ba003c0050156000c16780690a3202240d380070436021c06b89f6810f088406c84c9032e01cc05082c7017e1c641908483145a015c5ff4007859e02dc003850d13e5001e163871900ca120c4dc400580060b3c03484c9032e01cc0008517000a260c5118a4714f627f402b82c7017e001c04d8a77018610d4043856f0bbe15442c480a3041632da04dc001130601644fe8a7b032e01cc28d85170a32328c28f80a311aa21e42a581570be61e5c2b48189030e06dc0628c30800f27f4000898300b20b3c0578032800b000c1678069000a034400380c30136035e1618a0709061c6204dc4c9032e01cc0008517058e02fc04d8a2d12ee316c21a80870ade177c2a880a300aa30ec61789c2813702fc163819700e6145c02b856b06aa028c2a585f30ad2026c043843481370004147809b12dd021e21d80c5007a016461881bc800f000c167806901ae048c06d8007018a00f4093819700e602fc02b84c906aa028c2a585f30b0a15a404382c700b204ac036811f037a32dc21d84c706f904ae1aa8057032e01cc53e84cd0459049e0438a868247000428b898b12e62ed44c482c70a3e235206bc2cf0a36061c06b80db810e280a06bc2c701ae021c4d1817509061e5206bc517150e269c1fc81750f1d03461448a1c818701f428c85a7043502be03c80ae8177000428c898b12f225cc2448297113d02de28c81e71906326a034c00300d201f428c821f03921314260847d03f902be06280ae80d3000c0348a23146e071402b8a4713fa0b1c05f8bc480d301a426084c7098a116c00184c9032e01cc28c82cf0112069c06c80b7052e028405d89f3189a270c1638cb700aa21d42c58321181902ee14b819700e6015c0e28c370af615dc2e685ef0aa6160410a8321014602fc28640b7834e0cf2050cc9d143902260018289000d01a6002826c8077145c28c886d10f200044c180590a3629dc215842710d621bc01d844a806728dc523851906ad001600280030992065c03980010a2e1464167828912ee286c50e89f300b2033414b82c7017e195c43a886d06420fe40518a290a9610d42f9843b0ad206ec0de817302ea047c4d78995008a01b2003c087145100160198a1b052e000c50e800500b2146c28b8519059e001c4f980c5007a0b1c43683f900d228a2043c3f901b500ce001800500b2132428d8517059e001c062803d006601a621a843908a200ee1f4806c8067031402b819700e600cc14b81c500d215342fa855f0afe083c1108c41007605c40b0815d01ae070a034c069149227fc53e80bf193d01a61a680a3018630d201dc0c5188900ce28d844d0a2e28bc4fa8a3d14720b1c1fc843f1195001e00182cf0a36145c1a48187000e10d421c845107860282003c2390a36145c28c844d000e0a5c05d83f90f1221fc445886d0f8e020c0d98990800f146c2268a2f132e27d451e8a3906760b1c21f88ac800b00044bb8979052e000428d8517011210d421c8451051e0f0c4b740038a32001405580a9031a000c4f089e713b601dc02b824b000e1f144f7822f0462086c1aa89d9131e088401c8033001202d44eb4033866e0cec4f4826106f5001e4ed824b00ae279c03b818d015614642e284c513d2116c1a680070462087c4c781bf010d001e4f385c513d20d34262845b13b6063400380c113ad001e125805714fd000e00280ab000213b42738519000e000c4be8033007601a45184087816e303a01dc003006607cc0028a1f14aa122464581f3143e00044be851709da139c0d38c4703f211ac52e845d129d00ce00280ab0a321304473800314aa171452b834d000a131422d8a1f180a015c039818d006600ec6074069843e00ac043400384da01a40038005015613b427385190006034410f802b010e027a068c00300d2034206ac4891935034628c833d052e049c2448bb9059a21d2043c1f908d62ec2034c00700e600142e28c950982131c0438a2314f2015c125812f14e6063405681a713fa01a453b88810146152c2f985a919520c0c1868a6314ea0b5c1e282f8810f001426080ab0a32239c043800509821714039818d0066028419e82970512270c51289f300aa035c1a680c1014615342fa855f02ba05c41308a888143146c28c8349030e0cf414b80d1051e28944f980a11329034628c89bf139e))))) (q (q (q (ReplayFast.packedGroup 6 0xa96549812515190a8e09d8137025a2c0a150c0ad054210d212bc517014e095a150c517014e095c12d426b8746147202bc2a300b2015c12280a704d6016c02c82a08547091408f83f50a12143c053825b09020df2150cb3b025a2b2a122c245015a0fac21b829d80be017402d8b37051a2db214bc15b0a4909161ea861d0c4a0a5c16682a904890a5e30e862507aa183c158824597ce056e0ad860284830904122426d87762f4c1ca426b82da0de20a6c14d0ba5096e02d805904b62a740948aac84b704ec0968b1e84b3188c24b862084af2f841bc425185ce2da2127c697049b125c349415d8a0205745f5424987022fac22085b90b9d091e20f83a881e3064c1628c0681df124c248891a81db03bc076870b01e21e6a076c0ed01e61d4a077c7250efe03bc41642458c0e185c079860a8483090431580f10c5d090607780ed0c9905ee2e1817a847f146428e423988361132119c42707f508c60478238845f0fc4288422581de0892116cb27051a2d820c4c07900f60622115c2bf059904861f381d28233046409083948453048408c4227857e000a05dc07f00f6104405d422587020f6c1cb4133826616da05dc38b0175088e15582b30d0d08760ec823a8437087410d8b0d02ee2b8a10ec21d167d088621383fc843f05342ff421d960e05e456d421b82e605d45684215804202ac0578be90141073e2138660839b07340e784f681fb03f4143421389f6148a108c05b00be0f2a042c5470109031e0cf80e3014102560638094841f1084047818a841b0fcc28a420b8896113c20c837a84130e041eb8396840b0f5c2148c8f088604ae095860283e703ec14241eb882e1472087c417075104260878013021107a628b81e7882a14720cdc19b0de50796177801705ed078e1a0837683ab032404a41d38a1214420e5c4e90a21072613b82a4838b10ac20141c3870207441ca41c1855a0a6a0dfc5170a3906f60e884290ba211020ddc42707fd06e6271829c836f099c168419d86b211020cdc4910dfd0666079817c832f098c168419580e601c40d9817a83230e0c200418f80f2061a08bc4130175024e08e811680930124049403d807a024a04bc405012d063620f851c8313107c0c34171834a0af20b7c41b0a3905b620e851c81c3041c08780e10505059e06e80a082c7004c3ba416185ae001a0afc0dd015d0576091811882b704ac220404180821dd2004c0170011056601f877482ab090c65b415388e22f1a033c30f1785014e029806680c7014c031408580e202120a6c5f10bd1050e2f885bc827b17cc61c400d8be60032099c59d0b1904be2ce85668257175c2ea41278bae171a091c5d70b8104862eb85b4823b178c2ed411b8bc6168208ac5fb022904662f684e4822f17ac27241158bca1392006c529001903a62848bec81b703341be409980f2026204ac0790129036603f833081af01740f240d580fa087a069c07d0439034628c82a28187145c20540bb8a2e103205bc517081102d602f82fa815f016c08b40a380b6046a050c05b0239024e03c8092812301e4048409f80b6046204ec519054d026e28c82a0812f01ec074408980f6059a043c07b02d9020602f82fc80db141c5eb406580ba2e9a02bc00113110156000897e807700044b94039800225aa019c00112e100be000897c803b00f40628774801300ac0ee400780be0bfa002c435086e0e3c2064003800630040028cb313990016001815302d60014646802e800b000c002800902a605ac16580d90642001c63f81e902c60a2c03b8c01137e271c01d82c70065001e00180050012001c0fb87d680133004000897d051625ba003c2cf1802001c00e807702a605ac26480d906420c7c01d8057015201940cd84c91802001c0048c77014202fc16380a317fe152c11085f3181231042b4817100a9002604380c300120b1c1158bfe801326645068a2f045200e400440579802001c264803b00ae019614789f280af145c28c807b02de037c5fb8171033613246008007014202fc16380a317fe152c11085f3181215a402ac1b7024226b411189b0807730044df89c71382064c05f82c717fe08841118c091389007603b815302d63004000897d12f625bc121805503360b3c6108973003a0b1c604822101122ffa019cc7f0cfa272c1578064803b01dc600800112f630844b7897300aa066c163801d12da034c0908033034626241a980a30a96153c2f985ef0ad215640de8115084a0362019c001180225bc02a80770a2e2fdc0b881b70ada15bc2f785df0ab2154408a80a307660d4c21c8988803b00044bc897b18ee25ac11c8225090e1f4a002c00302a600140e981ed000a31fc000898312f20074244898a803b0abc05c4005800600140a9801d0ab9001600184e7000a07e4287400780aa015c4e140059802027a001c00318fe02040018c7f000a001c52a8a310a7607cc24481f318fe28c4521800112fa07c40f484db14ba283c11b84cb04461ff2003c005059e000c63f80010a32001c4c18a4713fa28dc01982c7052e00f4062887910ea00ec0368a7b094e12c443b887308fa136a036c03d18fe01741578597098201b40f48236800f000c00282cf000e139c0f8850e810f02fc05a899880db033403680cd0a36145c27384ef00f2310404a818502860dc40a48096800f31fc000897b0176) (ReplayFast.packedGroup 6 0x62c0c380f700f600b2243c4c509bd030e0d480d0800b0014061448581520de2071c19f01c602ba241c02b004e149c23dc665000511be05482ba88db03dc016427b84f209ec01642ad834e053a14dc2ad0a4a307c14d44038dda1b6c21286c885ff0bfc201882681f703ec14342fd855a0bf414d446b85860b145a9446985561cc2232c2b310d1118e488835f123d0cbe5d6851d082a0cba110c2b104411136148871e88930a44413444781520af221ec4eb0a2107f6100804103f910ee1c1838112650e6e1cd82828867129422f442f917a0a4441a442d823a16fa208c3f30a21103624f87b8875f0bac1d743bb840e0eea1fec4e307f9102e0e8835c8737075c0ed802c8443109c11085b117cd0ba617482e711e508a6114839a84fb16c417c406380c609f44b243cb8796123c24a84910ff1102621384291265101e19a8352880b06140c380450215100e1ee881887f714141dd435d8ba217f41ae43f987be06f45e843e98a1e145428483f486bb13f4214835c84fb12944b1422187060882098c27d013502ce059813087b70a441498738879f056c2904233870608ca1e5c3cb0936125c3fb43cb92ce127c3fe43c7882e08fa1e0c2b1191d0e8614888dc87331dec24f87ae86bb14841ae844086c712441b14397896213ec290438b893e1f021c4c419047d0e16214852086e709c4281811486df1154258845e86db0db424a849f12550b2e13382ca86db1f8424887e286d7048c27e838108520ee21b4c3eb0a12144a1b1c4950ef10d861b884d886bb0d6425184d886af011c04c43558902143a1a9c35306aa127c24e87da86ab1fdc250891886a7124c24884950fb10d3613084e0867b215424e882486771c0c24886f8867306cc0d78762836306c43c943378052005c0854335884208fa199c41906e21132198c59303210cae06a802b17790ca627d84ad0a410b4612e82d0864f0af40684325894e12c44844063894e12c44b0405580aa018a119c23317b60e52027c04f05e90c8e09c814e86431154258848c863f0ab4443431d81e6082218dc2e717a1019e033890c854f0f5c07981b3054e0822109c4ad04250c663d484970f5906c60d8873a85ff0f7c1eb881a837f104c0df42fd983e148a17dc2fb10aa123c42b42fb892e124443041e189f607820acc0cd02b107161c381c482ab02fc0aa42d783460b5a17cc2b117cd0bc6039807713ce01d419389dc85c3145c28c8087005218fc5de81a10005089e28c80ad003e145c5de8226856f0f9415b40978346025a129c04703b9054e23f8bdc8273028c0b3815081df03bc09c8499092e246209cc0ef12ce127448e40ef891e03ba098c2a3153e049454840c5882e0eaa059c2a3026204e4545408580ce094c4854067895a129c483405580aa054a031c055159a019c567403195f22afc0188062807b031401e40638166021403142d7880e10d20e3c1c701ad0b3e20e83ae856b0e0c1ca42a783a2174422242a18892147214ec29d060a0c2c5cd429d97120c445c74275803e003c20983a105e1093602f805915722b041818ac683c312b422f41df895a0ac410941ad89ea13ac1e940bd860e2ae205cc0b917160c4c5c740b986120c2c5cf4057874a0bba02ac055061e0c445cf4055972e0c4c5cd405380a62d040bb8ae480a705e40b98adc8003015405e80010542015c24080b9052a014c1f881ad06ca07820d6c01f001e0bd402f805d00b61ae437b82e7166205361468b68817319dc1b2868280ab02f4240824e80030004150805700be016402a83f10c3a184c1af8615083a02e202ac055017b143c15a829c80ab015c0008053000202f407580570542077c126801f001e0bd4056805f00b20fac0a6847b0d2e1ae437b835f05ce1aa402a851d082610cc5c6414d85420fac00080bd01d6077c12683d5035a1bc4361814d0d6506b60ef81ad0d2e065c24f8638835b02f415083eb01d6077c0d684810d7106b615083d5035a0b9c1ce85af0b72065c13a849f0c760e045f54275893e190a126c2a107aa187434886b10dc21ba41f582e708f61b04372838117d62f4c1cc41df80ae077c0f0c4970dc1077e1b2824c835b1ba438086c7029b0e045f58bd3041102f602d80590296000402b805389020b3c309405180be01441828b1480a3017c02c8a8e801b016c02c82a680030a8402b805f00b600340288001060a04dc0968b05074a2cc2000c051001a0b5c02b86910002120434b836302da1a22028c2a1001a0f9402880530d190146150800d07ca0b5c02b805106ca014c05e40b981721472029c11300a502f624086c680a70a841f280ad00b6016421b8aa080a3017c02d80590d82044c54d400d85f2003402f805b00b20a3454d4037953204a4554400d80ae02f416b82f905420f5417e86050d221a2c349847f09021a5434b850303c2077c229835d05f6014401b82e100a614f409e800d035a09d41c2814d08850bf618282fb803e003c17a812d00be016c59842f985f2017c02e805b025a2ca217cc05d00b2016c54a82f782522a92177c01f001e0bd216bc50f056a017c02d8059158a04b459b42d58526192a167c61d06ca188a15bc50900be016c1c483ce856b02b4284843680af015c150c29d015a074c21b424582622a4a02bc2450542015a153c2a3054e04d4157c12915150a9e02d82a300b2)) (q (ReplayFast.packedGroup 6 0xabe113801b001e05bc083403780b6016415780368a630a2c1448b2a851b0a345b341198702046215ec0ad00be017402d82bd04eb09d45968289165113863fc84a1123513465f184eb045d133624b883282e72d6c5a68173162d04ce09b80f30265132e038807715bd0aee05581c9057512d65cb84cd16ed0f860ec8286816302c41f0878c884b109c21288fa851b0a3459744a580ea01c457744738b9e1102218c2b110f905de0bb8ae902e62b82205c1570706165426840b181620f861558c1886e306cc3d8431b86e2138217cc31b05f10ebe148885885031d3c24b8750826704cc1404385881610c20e6c4eb09e213d40e6436b85662f9a1a4c4730a610cf61ec836a865b13f41c24089865a0222176c41905d90c5e20e83ae85a701e43b842b580e2132a0cfc19f18050126064804884c723dc47f842911f908ce20c8450834306841694141828208cc1848301158108ce5c4830f157105060a08b8a833b10a414b4167867a059c418826305f606340b5c4e706a9059e410885504c610840b3816b10a20b9c24f87c1011e07a44238863056a08cc21381d1062e17440ce834884c70f843938263052a204a1f0c78102ce05ac428826310262fa441f8863071710a41e0831b82561292131c2fb10aa098c0b3c31b02ce20fa131c3550902142441f816b10a2218c21482630715059e0b3882084c705ac42884ff04c50f3e213829682cf05ac42883e102cd0c6e0b5885107ba2082131c4b504c6128c1ac83ce82cf2fa439340e7882e0fb40738167075505ae0b582fa84732f4c1de416b867a0c6c1b88419047205ac28e44a9882e12a20b5c7810a32145c0b5880302ae211a18dc12117be20fc29983ed10620e0441083d50846216c5f585bb03a20c6c42a453390aa1274412841906e211420a0c141172d14c6229832903c312dc0f04337874a0cda21ec1a105790ff621e828285d30fb428a42e585d223d4172891287870f0c26742998bfa16442ba83fd05310cde026833705e914be15582b3115113be277883885db139c28e426384c61382167c2ed059d14b620b84508a57109449e4529928610244ac45278a4e2c8c0968ab08a4f04ec0948aa082830c1456140cf819e0df209fc13f028109160d4843683ab091415882b30e5903661a081d5002e0362291c41703c9148628e851386f610641be41cd839a0352286c3c50101142e054837c84870f5428a413d8326090c09e45078e2e136e250874e89ab1274388446989b60aac44e443191ca0aac44c440b85620acc43843958562136a122c4690e8105060a08aaf025a2c820a0c14104890e4e159886e855f04ec0968b1c854b127c3e742a391060aac45e421d91120aac46440f785460abc15240bb8702102c1ca407f967210dc0d4828b170901f61f983eb0861009600a802b05e9008e03c807d0439006605d801900f2009401080110046041c085841501ed001628b80ab00fe01ec002405380a613520e4c07d00f6072208bc129155502de11d857305a502260148393022e022405b4505892e219227bc49f0e1913be4208365103513b6392849d0e3901261a1804889cb03cc3d0425f84be08f2061c1a3018510ce23b843287770e0427e8c8f08520f5c1dd43b187de0ec2271c47b05b2000a26fc04d075113765e7838117a9136e47582b310e513662408514863f231c18f893c89ab2b4c5878175161105e65888ad502ea2c2a0bbc17902ee2d0a09fc129027604fc54f403385c200ca269c0a906f5039e07380a08993004c26444d184e60a62044c1a30111133e0d380a2855f04d415182ae899701d40398ad8899300a41794275851a09d2263c7230e4210a439541638146027c054816285b70b6c00344bd803a07ea25dc0dd013d117e0d280a281ff03fc14340f584f600b407a8284843f087c29240938126117a18cc791036e0c6225bc11d0c010ede22982f78a0204620f3c1d10b3d043602b800104a2093425d850f03ce00042018057076e043417b8257090212dc363410d844e006c007810c83cf00340f344bb83ce015c00084290526194a25bc36504b5079e00083b9076e12dc113801b001e100c086c3f103ce043225bc3b900b601640a543b980ae0bdc00043b7849a144214ec381077109362848057049a193c00084290ca509d61458b64849b142402b8001076e142c201805704a2084402f827504ae0a74126440380ae100c21484270d7d0ede056805905260c8c17bc62508521862128c68d08521a62108c2270a3904de079839c80af015c000842300ba016412881370d8208441f5861d025a0bda128c05700be017402d8b28826f015c000805f00ba01641db8b6b156a04b430e83f10d621a4402f805d003e003c37082f504a1015e14680570c3a04dc02e8059040202b402f805b16720a2459682bd02a6099c34886e508ee1ba209bc0a700be016c02c801f001e1204348837d16662a6c182830f16622cd41f882f480af029c02f805b00b212dc240869106fa2ccc54d8305026e0c3c5988b0500ae2cd225bc05d00b2080437082950cee099c24b86e8896b098c26d43e78a120f9a259c26103b2080a1f3c3e70a2512c60ec8282895f0fbc06244ab83b22f02254c3ef089512960d98442891b035411d448b884e2f9a0c7c07b031d122605c8ac288d711ac5ba82c916ad062e053837881ef) (q (ReplayFast.packedGroup 6 0xdc1f081d901c2005c0bd84b109e2094415e802f0242054c25d8007005a00ea03dc28100f3126413d4037805e00dc14284eb06aa13c45d58286806f00bc0a98037079612040d64037805e054c09084bb057a006c15c828706aa1204275828303b60d5c0838029000e00dc08b8129014d00de15c8037170a04a403c808315e901e623a81be80770ae4096401b805e00ec00d80c50509006e01d802f082e0af415c80f9020a01e41d4801b05e60b64001851c80f313d4127401b85d6006a01dc3ed005d00b6150802c805f0af401780a503920aec0208039003208540558435007604a429382230cc6073c336403b8c3e18a4306860902ae186a01cc21500f201ec07b81d504361822017c02f03b200e42588277061a094404680ee807300bc25884eb0a2200bc1f083a3053212c2017c02f09b20f2a017c02f060e0f2a017c02f00670af4116402f8796136413581d703b6089c017813d06a500be13581d703b6089c01483cb057a0e941d1802f18a602640488bf5000a0dd4057834702762f24016402f87460af404281590a3a0ae40178033007600e40ba80b0810b0e8c1d282be806f07540428036857f0d2c1a9413b87aa0ae408b83e502521d1439987470e9a0e2c384412d822e0afc094c12d027604a454b412d963604b4553425183b2094423e84b2861b010400e8309819608f2183c05f07e902161018475070900b615c82ef010a0752002c089082600140164287850e126c24c84970fb10a1e270849d093e1f72020c0410eea00fc1434267975a0d4a042c26701090abe28d85170006138c15742f58ebe0bb624b875a856f125c491410b9252125c49340bd85da0adc1898307061a2aea05cc489017202f408542ef96f22adc1828b7e85db0adc176830906022b32176cabf061e2e4a16ec50f09ce05ba16ac1fd05050b4617383f8856f0adc1688303060a2b3a168cac906162e92167c41f08420792135c283050e13c41354085955604a454d4067810a019a166c2a10a290afe3a484970e950af60db814a856f2e545c883111579029e0538748806f150401b42af86960952131c0e1050d05360a68263084a240214cc4f10a3909fe5d580ee84f712743b64085810a09ea133c12d16620c14599410b81722b1a00dc10b00350996132826684f70c944884267926e2594215852884cb1024295852882970b441e540a18142052a12fc37701020cfc16e417b82f60a1a033c067121d0976176850e84b7125c45d425184c208dc11e8065097906c612883390362235a085c4f50215016620d80588113104c044425980e6132a09ec38d062d02fe05f813c84af199419742118a020842128c7930e1606d43d4417b809a0382045c08b04bd02360ec83e1096209e402880e1011a1232028c0d500a1042e13c817b059e042a126c10b0499093e1c6801a849b03d4013801a812b08d404a424188be0b320a7c323034a053a07ec1db01f9080e1ca8468838f099c080c203038e0802006c10103b6075c006410185060a1c080810a801b042c0068284845b09dc5e0822d087a2f32116c2771782086404d422b86c60e62113c10b02f60a120fec4f102dd07ee21584dc81071c2c3a780830e2d06fe248876e835b13141b041a187de14b20c5c187005905ee082817a830f137c1d5408781be021a0bdc0f90059055e159848b084e055c14c414d84c6109c21588f8824b023c210818680bb1064269401f80ba007a08bc1170a5e219a08bc2ab086104360bd8400800300040d040f5800203d2085c00104f502b60008264805b000401640a7893a1d0a02ec491092e243202dc381076d01661f9845080af127c3db4051811e08ea00fc905091e240a00dc0010735003e1758bee801b0004080846c800302b4006828700020ff41f68533055d00060008423001a003c14181ad0455003e126850f001a029c02e805b003e006c007848106fa043415b8be902160bd408b80510a7e049430b860b0c420b9c13f822c801b0164056800d024207ec29b400d837e016402b82bd0a6a003202fc50906a900361f482b70316003430c40578002108c02b805900be016c346850907a60e3c34784270d3102b60df80ad022f0b5430940ad837e01640568121056e003c00d810b05de029c12e837d0a7e01440928258815b1864149864e80b3016c08b8059027e045c05683b307da015c000818b001a094208bc3b3037e0ee4056822703d502b605683b3029902b60fe82bd037e02b408b82cd04ee0afa0fec3b3021a07f4120822702dd0906177800f037e006c0858227014e0904028853d0a4107f61d9810d03fa093a0a6c00100ae10a4201825104ae1aec02f805d003e003c17a86fb0a7e0b9c0a641bf8a66000402b8be90806096c21486fb093a06fc355425b97d214cc00084030d8612740df869a842311542194117850a084420b82ae806f2a8c09d8b24801b016c02c813f001a0e9401b805f00b2096c29f8305022d150609681291565062e113816d031514fe02f805b00b22cc429f8b3280a3017c0288b1884570af4056810d178208aa0d6c05f00b606b212ec24d06a907ee15e805d00b209740fd453f860a2a6a29ec1b7057914ce1f9853283fb0af4053805d09b2099c24083f303f9031627a80c48a77023c11e4205856208120fdc1d903f514de31d849f0d8514ce02d8059029d) (ReplayFast.packedGroup 6 0x2bfa0aec16503d201bc047814d04b2067c056807700e22bfc5008af702de1424074816b07a60e4429c848515ce2bf421f815d0ddd05ae03b807104b2067c56b816b098905be047807100ee0534037825914022bdc0f4819f15ae2bec040816b80e201dc233828f15d50596047807700e205344cf8bac829b07a4047814d00e201d44cb8bad179612920acc51f02ab1a14155866a829b01bc0f4832a815b07a4047807300e202b40d18259024a2f2c56e40ad83d210d2037c33500de07a412a406f811e01c403b825900ea2bc414f8af702ca07a40378435029a2bfc056816b15e62b9c1638675084e19e20a6c07100ee130421a8b0115fe147c0ac408f829a0bc4047807300ee06340f4816b02aa1a84337869d0376109c13e4155893a1b8c0aa867a82d71ab424e86fc82bb01cc03b80750cf21b3407e80f9066207020acc1590d59056e03980750b1e056c33a86dd0382197a0adc58f17b201cc03b8075037610040dc866a82b31264382415580e61ad411086d2829b060406ac0d50a39052e0b780d585e2120c28c80d51955052603c80ca828713fc14d411d85c20bc2089c6e709221b8a083c005105d01e60a181b70526050c240824306aa142427c8bdf00f20a544088809102e044c2148805077e16fc091811d0c06203c292847508a6041a0a1c293052a0af440a8497101d01e6149811f00f2120417d413d88a6026a001c519000504ee20b83e30895007600e83090ee9021e0438406817b133c225405580aa058405e41318a2a12040a5412d9066125c416412b89020d32031c06312bd04a600280ca822f120400c410b8902098418d40c5818a2d7a083c28908c1041610f85fd08ae070a081c005103e007c14881b7114903fe041884c80a31efc24f884c8083010402840fd857a0014400829110dd038625380e081971c9424b80fd09d9003e007818a813713f41c0822880f3006403c83db05262f74287876b0eca13ac3a380ff05520acc397809b01a20b2c03280e30ed211dc06540ff803201e41ed82930ed62f743b287470a1e14243ab876701fe1da40cb84950e2903fe10984b7042101e600280190e460a544068bdd00f2071c28785091072044c427881d02c6020459c8475109901e600c80050e460a544068bdd109e214c28785091072044c00f84770482020459c401981fe097400c80ff00f209743a78497020a1d4203cc10300f204161a6850f09ce0b3203cc0ff00f1040e07f84a1093a1c5a07fc3e7057a0b7428a82e90a1e0f5427c800505260a543be880710120e0411281130471029e05383c081fb1ca41aa84e7175603f41aa872b0a1213641ea84e70e361c8c26382f9175a1c1a07ec19709ee1c9207cc10b01f206dc45940f98522001441540bf82aa02fc2c240f789d6104207ac53b0ac608c2078c41707610386214815b0659037e39482910e7d03360fc8514819714c414640b9880e304a05ac0b5017103165ac830b1555000e15c80028187009c00981dc816f10a405b40a986ca02a205bc4fd072e12dc1b740b181022e72045c3df08520cf404582490c0616ec0a1836706b60cb464781d10ba612e4104844301e603c2055c429015311040958328814f0cf430140a58f622164079892c81330e0417b409587be13ec21484dc811b08d40ff408b87be0e042148bea8113127c3874087842e04c2042c49f0f85020e248816680fb127c3dd4041892e0102035c0cd06f5003e1c6800e80cf13f40ce40198a0e006426a4047808e0252028c04109322452020c95d093a245a011c02305620e4a01dc0e3064e0694068403387e21362017c2ad064500b65aa82c916e5003602980b0800b0034016800502d62eaa002c00503b20d4a002c00505aa0032016c02d09620f2a016c00d03fa0012006c005001a09dc2588406801b0014016800d031e10840c4802f01dd00b6002802d006500be26c8355005e0c1a019c00501de00ac1e581d900a100be27581f2805b13641aa84eb03e60a1408183068047225415588dc8037087415982b110d5001e15288a4800b00142558032800b006c0ec83fd003612c4275835500ce12fc00380fd0082008c12683e104f2076401d8005010e03fc045826f09e20af415c83d507d605240a2807d03561474017802d04de0f5401784f309ea0ae4040806b068a02da035c25f05dd019e00380fd003601041f084b104f2076401d8005010e0af415c847f07a207340a4814500fa08dc11d81ff03560b4a017c385005e080c229849704ca0c7c21d815c8083006c25884eb06aa03ba01dc3f307f900e60fc823c8037001c00d83cb006f0fcc26c402f85460ac4232401b857a006c1a983cb06aa139c28e8413005e0e14115836d006e12543f787fb0fe61f24213840a806f225c4b4895b02ae2522017c22b0922127c3e587f50fe2055c3ff402d829a019c5c3402181ae07fa002c0050112008407a401b89a2001a00cc49f09b5001e003804100d6006413181d9000e0104035801904c607dc06680cb02a6121c1e54019800e010406682bd003a00bc22382af03d5001e01782bd000e09dc5e08be503b6006426c83c7020e037c19380a90186082a00cc02f000e09dc5f28bc103b612c41f6810701be2f32003c02f057a0ae40038011004202ac01c8019020e105c1f681210872112a003c007006e07641fe40078036)))) (q (q (ReplayFast.packedGroup 6 0x2a2028c2bd0006233402888d300de0af40038003090201c401b83690066232c45f82d1012d01c60028003057a0252028c2bd00e2000e00280030522210a001c2910006001424b88488007016c0018bad0522001424e882280070144160805b0a32000c13080f504a90146148805100eb0a54094405180de0a44002803700662fa402880071052029c41b407388f2001a02dc075093e026c24e849700b601cc06c82911156042c46940d9800a01cc424810b1045026e02d80050f7a0a443e8407580b6001404d884280e7001403c800700ea001406c80cb00e600cc4144073800a0364065806f01fe01cc0538be9106d0366148807281532fa445f407380b601d4039802b00661cda039c05b012e02a402d807517be233c03788cb0ce60014405811f17d2001c03988be8153016c002809580f21cda03ac005012a01d4424409580b6025404dc29111990256148805b092e234a02dc0950262016c1f9802b022e1d7a04ac13100b60fcc04a829305d902560028075892e210a02dc007000a02a403a8be901b2026c414883700b621241b2884305a201ba02dc82917be210c42282e7012a016a04dc0e1000e02a406c809b01d62fa408f89310da2252c5ef894700e601ba070c0070152036404d8be902620f541b2806f126203844a440eb80ea248204dc0a900ea026c15b849f032e1f7a04dc06f01520364003849705ce2fa408f809b0c621e7c03981530f49026e24f813107aa04dc2d780f300de09c427f813308b2045404d843b032e1f9206cc0a900ea2fa4003800501fe1e8c07c892f04e203cc0a98941127e0b9c09e805a8153001403c813101520f9418382f481530364054806e81b3001406c40a981d610a4003813107aa00ac0a9875d01521d7c0cb875b093e1c4a075c00500f21d6206cc0790ea90356180800681a70c1400340c98622001a05fc2e7000d015e14583fa803f109c02b4007800e02fc0cb801e817f040c05f8491000a059a05fc10309220a4445340578706087a003c10300ae0a440034057800a015a003c007036e007a05cc079089902de240807a805b00b416182c516a102b605688c3000a0a4441e40ad815a1fac24f8938815b065c49d84971271025e45a825b116a025c07c8bdf116e0d5428488bd1162228c23a80b71171025e0028079006e1cd2000c001017d002e000800a811f125c46b408b856609cc27f83810852323c1eb810480ef1244462407587e204c2039c001011501c624b88cc80df23fc02dc94d00b6125c4ac405b80e20014425806f006612041b48bdf124a24d44a982e704e2016a038c00500f21d82037c00510960f54098829111a9012614880ca8057001403c4001812e000415e807300ee01c4015806f0dba18d434286ef00921af40c883830b92043409781af033205f4313865501d603dc1424049805601bc37780010c6a0af434280970dba01cc03b807101d21b2c1c38401021a17240d7812f0c4e05f4075804880df00ac089809700e601dc03785dd024e01d404783ff08461244249848f0df20ccc352408f812e1244369407580e601dc36b8191038a0ffc35b86c5084604ea037c07700ea023c247832100de0cea047c001023a1bd424e8bab0d4d00ae04b8001057a023c3168635005618ca047c2bd0172023c0568684811f025c05c807300ee03240ca856517b206ec04740c9812e0af4039807700e2192433a81bb0b9204bc0cc86710cfe000408e82bd092605b433740b9812e0af4039807700e202e4064867503761724097817d01d62f940ab8658819302e404b807300ee06542b28bd903761b4c24886d68173025c15e807300ee01c436e8685032a06cc2b2810d17b2056c1bf8383070e0ffc13b86bd0d96108c28483e5045e00ec1e64097812e02e4353849d0de902e624984910d49025e20980d48093105c0d083ef01e212bc0248baf0896025c12c4001857a052c00040ad85221952015c2b10055023e1488650805701cc03b81bb0b62122a000c02b0002101a015c02b0002000c133402b80e600ac211808f015a19646398c1f06d502b6002808f0056108c03980750522050c323408f8002023c01582d70dde19ac342807305720aac10c8b3f036a189c14880fb0ca9023e01582d700e601d404786850cd60ae41558b44811f00ac16b808f0cb201cc03a82b905662d12047c02b05ae01cc03a82b905622d12037cbdf033500ae03a802b00de02b40aa808e815b01d4015806f015a196415c82b116e102b603a806f00560ae41598b70811f0ae45b8406f822600ac056819b00de01c403a8bdf05722bb40f18b4f087e2dba037c02b00de02e404740ad805601bc04780b900de0324056817f005601d415c8b4f162604d45f48611052204a2064c06f0056023c038807501720ae457640b985620acc32c408f811e19ac342807100ea28041558aec815b116c015806f05b61294047c18119561472015c00101a600ac12b406f800202e403980751692023c03a8073169601bc377851f05722d12037c07300ea0ad400080d900de2d1a047c07300ea2d2425182b5000201cc03a8b3d011e10fc5a3834101920de2047c07300ea19e437780fd0c820bf427d819b17be126c375406f887e2cf2000c08f029a0964038807700ea2bc403780ad15ee11bc00040ad80ee0534038808f02ba2c0403780ad02b2) (q (ReplayFast.packedGroup 6 0x10dc2148b828027016c00284d901be0f4407d8515024202040988069005e018c030810b1702004c04581a701cd01a606f807d09fe03ec083844b09521064075809701160b940fd406389b2001409080010066018c06f405b800a136406f807d07a2024c083845309fe038413880fb000200cc034828900b6048409884610bb2334c1c380eb0896018e017838900d5016e26c807d07a2000401980050a1602240e98081026210dc07a81408003074c000405580aa03fa02cc005006b028407f400f80f20124053400186b20f4426c8005000200d422784510a2a08cc040800f01d611c402d813503f2022c057846b012a2e2a01ac035026d01561488104806b00d40a1803d06b2036409880f5085201640318055058a041c07d82890516114c230842d077d018e12280b080b302045ae40558102035201ac13d0522002e04980d90231000600284d906b2016409783d10276058403c8b5d018200040318b810326044c02a8ac3005e07d40f78b9d16c62dac1a780350496002a089c1ed05122daa031c4d907a20d6402c8161000a04ec5ae8001025e053c12284c303f207b45ce8ba1173e2dac21f845d00c500065bb82c90002130c5d0400196ee0d641a884b50112044c21f8001173a09145c0413b827604d20a1c0b301b22194148807c802709d40f88012828310a45ce413d81fe036442e413b81ea04de07f80a10522125c08240a185220222045c08b014201b209ac131092e04ce0288291107504c60288291108103565c08b7f01aa2de2097c07901be032c06c811c821f003c28e4095812e02fc04a810e81ef0af407b40fb857a03ea006c2bd001900ee15e803a80d30af403440df857a037a011c2bd0045006e15e801a825b0af40d84129857a0e12093c2bd088d047615e83da82370af40b84119857a236208bc2bd11c1045615e879680a30af40284097857a025a089c2bd0d01043e15e88ae821b0af43c9410b857a0ae2083c2bd11c5041615e88d682070af439d40fd857a1cfa078c2bd0e81038615e881481a70af440740c9857a205a053c2bd0e79026e15e88de81270af44744089857a236a03ec2bd11e101de15e88e480e70af4475401d803a1e7201bc01d0f3500ce0028073006e0a44019806d056201dc026809b01fd01de0398033006e0a44002805f0259013641382ff00cd00ce0398291000a00ca01bc0730522001401b8153009a215c42e80b500fa2104045807680fb022401b800500e60a440268857017e01f427f82b102a6142409083eb01fe03cc14b83cf1722021621180e117660f22026c07305220014026407d80e60a440538005006e01cc1488504806f02240398291000a017c2408515025600dc1ea80ff00fa0214053407d8562019c03e883a80ef215c42080bf179e079c03b4073857a054c044807307d6010c028408f857a23941dd88d680e70f440e9807301022e5a039c3d1057a032403980e90242025c079808f11b501ce15e80510116025c00780c9000a114415e80f501fe236c46b80b311b201cc1a484ff095a09c422983b50125032615e808917be017c02884d900870af41ea83f107e6025c1c080c911ca235c021842908e503261c080bf179e16cc2d7811b019202d403b40c9857a23ac02188d881130af40158005019602e4095806f00920222061c0cb092e01ba05cc2bd00560014065806f092e037a037c2bd00dd02de06c84628167001415e83a101fd0136247816680670bec0198148803b013404d80f900da0af4214801d012d02ae148810681530a44419409b80da001404d803707e608341e8847101430af404b8291106620bc41681df08a6078204dc2bd000a02e404b404d857a013404b807b8522026a038c2bd0522025a036c2bd000a10ba026c005009a0af404b82910999015e15e8449012d013615e8097000a017c224404b84e2140c05f8453023101161c085af008716e40b4842900ad00fe0bb8178807b13ec27e80ac807303640554027804e030c0104007807203240038ab880732b1c0698b8e802f2b145cc80d31719004e54d828b156d004628580a0801f145400780130a2213a400883a7083e107400b8150803b03d417c4013883a01c2007c41d00e2003c0e58010801f107407483a701e2003c0fb8012801f10741cf800f01d203c41d3801d002702cc05b401181d2043c1238bef002614541e88011002f00f40fb8038802713641bb40118102016a007c187082e00540088013001e005c0748043075a00fc5df80448087061c02183a7002a0044009800f01d2054404f80b309b201ea022c017009a012c022805b047a0ddc26b806d015103c620e84c9013d02be0d480f080af015c647403b80760394057401f89f6114c00f40fb91d202d447140f7888e0df2003c303000d03d61ee800681e70f7c00340f187ee10e2001c415000503ae207800281c30e3c001404980f2012203ac29100e9003e20e800e81bf01e406f40d986ca001a062c0c5000d015602a8006816b11d400340a9816a001a053c00510b1026e002882c812b0b8c003408b87b2001a03bc315000d01c6240828680df0a4439d405b8282001a02cc2330a461142028c0771181000e15e80070006016c028835900e20164465836511a601bc019809680df0af400188cd00de016c003805106b201c402c88cb06be22ac19a886d0116) (ReplayFast.packedGroup 5 0x5e00083eb07aa00141ce80450261004e24b80d900a9000e0058005000603a400c40038016038c00083c3079600141fa83c50026057c06e8109066e142c09284050006005c04284270081004e00083f500160f1407183c3000a007c016849700b6004c01d401f830a108400182cf010a01041bb8427002d006605180138a1601e2007c14702c5002e000801f07d6003c017801900ee003c00981530002007c1f5803d000a002c01c804b852203fa01cc00b00020f54026400b80020f5402580390016026c05f806a807310a401c8061020d012e08c807d0209003e009815300ee000400f83eb007a006400783d500ae014403780710232012c0824071890210a403880bf012a0d7414e81d102460c74301810d191e0cd40944071890202ea037c00107aa001407f80d30852018605f84dc80af001402b82910105015e009815300ee000400f83eb007a00641ea8005052203fc41d804d88520f04103829c8027000400f83eb0032003c03b80f9012e004c03d802b812e00141588071009a0d64095840c802701dc0078019012e03e40a98001003e0fac00283d500ae004c01c80a8803f00ac030850906aa01d400f40618002006400783f48093125c030400f800a00041f8802b019603a403b81530032047403780890902003c02480b500a210a4040807f1745022600083f1017102160598377016e00ca03bc07705220014041885880ef01dc028850906aa00041f5802b003d01de0a9800107aa00140158073019201dc078827108a60fc404b80bf0131007e00f80fc80fb0e0400083d5000a114c05f8497179e03841b985ae80f304bc019406b837a2f3a034c7b500fa2194153893c80c700dc00083d5000a11142e881d104120814052406180f20124081405d90ae0a44083405b8212042c09480ed025a2c32016c001000a0fac06f401980020fcc00c848100020fcc05c40138156025a000c0010026125c2478116803f125c081400189b2007c09380010066144c11f810a803f074c1e88081003e00b2017c0050269007e26c80ef019a004c000803309b20014017850b064604e400f402f8026001420c844b005e02f400fc13f0185004e000803307a21364002801301be007c28a812108e204c402d808b00c211ac0fc802f06460174225406189b2007c00080330216049c1c4837a80b7001426c80df003e1044273810e803f001426c80df00260004019850b003e03a406d8322803f03dc14880ff106603cc067846a8027136403e84ff000a0384138810707a2024c000803300b6004c07b808900c203a4284809701e602fc00f8297010a2dea030c0890a1603dc03e80810262))) (q (ReplayFast.packedGroup 4 0x26001800b0002003c1f983f117be143400480d70236009404380168013002c000800f028a0fac0638183000612040a383f307e22f7c2868005040207fc00880470012046c19a804f002f008c5bc4013817e000c240800b0002003c1f580c707e205140a38bdf02220f540028019015a02d40098183003608040ff8011008e002408d8335009e005a00dc00b0002003c1f5800309020fc45ef80d702360094043801780362df2009c00306aa13ac240800b0002003c1f580c707e205140a3811f17be14340098101001b019424080c704c209a406b811b002a009404e8091001a2df2009c481000a08040ff826100122744027803f093e00c2007c00317be002c000800500be1204007809f004e09840804011811a0802001c00b0002001400181470022012401640118002002c00780038016000400183f30242117c04f802908f609fa001c00b0002000c1f58145018e00440c2842101dd0046005800100060fac063814507e2044400280130066004407b80e501a2005c24b8037025204cc047804b00020f54033837100c5005e00083d5000a007402e80bf00b201a403581308027000400183f1000a004c00e805d017e007c00b8034803f00140a1401780020fc400e83eb001604441ea8005002e006427284ee803313f41c0842904d9) (q (ReplayFast.packedGroup 3 0xe041de85bb03a22f3c16f8007018a010c16283af0776012a004c0030902002c0008bdf0a1a001405f8009002202d4009800d171e002c000800f028a0fac0638183000612040a383f117be001401281e50042083c1294013800612040058001001e0fac0638145028e0fc45ef850d000a014c0b9802503ca0d0c010812b04a5004642f829100e5003608a82910f05002605f80030902002c000800f07d6031c0a2814707e62f7c2868005002603fc004800d040207fc4e8805305220c62006c00900060d5427584810002002c0078145028e0fcc1f583f117be143408080c704c209a400680d7016a00543d5809100a5) (ReplayFast.packedGroup 1 0xc000800f07e60fc41f58005000e025c03680f9052200ac416400780060d5427c84810002003c1f9800b028e0fac5ef850d02220f5400280090266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22145 : (runProg 6 (evenMask 217) (s22145,get4 s22145 0) p22145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h27 h28 h35 h46 h54 h64 h80 h84 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s22145 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z6336 u80 80),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R (R Z2320 u46 46) u61 61),Z3884⟩,⟨⟨Z247,(R Z5538 u117 117),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6688,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u124 (R u84 Z2710 84) 124),Z4457⟩,⟨⟨Z483,(R (R Z5692 u100 100) u127 127),Z483,Z483⟩,⟨Z1829,Z7026,Z1829,Z1829⟩,(R u57 Z3032 57),Z4698⟩,⟨⟨Z687,(R Z6004 u35 35),Z687,Z687⟩,⟨(R u57 Z2086 57),(R Z7778 u35 35),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3521,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5359 u100 100) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z6424 u35 35),Z1076,Z1076⟩,(R u126 Z2394 126),(R Z4026 u114 114)⟩,⟨⟨(R u7 Z316 7),(R Z5585 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1495 u94 94),Z6761,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u62 (R u54 Z2792 54) 62),Z4527⟩,⟨⟨Z547,(R Z5762 u114 114),Z547,Z547⟩,⟨Z1885,(R Z7198 u80 80),Z1885,Z1885⟩,(R (R Z3232 u61 61) u64 64),Z4790⟩,⟨⟨(R u71 Z745 71),Z6084,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2173,(R Z7829 u35 35),Z2173,Z2173⟩,Z3656,Z5026⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5387,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z6492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2475 u46 46) u64 64),Z4227⟩,⟨⟨(R u7 Z343 7),(R Z5619 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1606,(R Z6864 u35 35),Z1606,Z1606⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4594⟩,⟨⟨(R u28 Z566 28),Z5818,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1954,(R (R Z7300 u35 35) u80 80),Z1954,Z1954⟩,Z3353,(R Z4837 u127 127)⟩,⟨⟨(R u1 Z814 1),Z6180,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2220,Z3722,(R Z5204 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5412 u117 117),Z141,Z141⟩,⟨(R u84 Z1221 84),(R Z6604 u35 35),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2637 u35 35),Z4392⟩,⟨⟨(R u65 Z421 65),(R (R Z5639 u114 114) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1720,Z6930,Z1720,Z1720⟩,(R (R Z2930 u118 118) u128 128),(R Z4650 u114 114)⟩,⟨⟨Z623,Z5844,Z623,Z623⟩,⟨Z2042,Z7493,Z2042,Z2042⟩,Z3445,(R Z4882 u127 127)⟩,⟨⟨(R u27 Z935 27),Z6260,(R u27 Z935 27),(R u27 Z935 27)⟩,Z2260,Z3824,(R Z5271 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5343,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z6352,Z1027,Z1027⟩,Z2342,Z3976⟩,⟨⟨Z270,(R Z5558 u127 127),Z270,Z270⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6712,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,Z2735,(R Z4470 u100 100)⟩,⟨⟨Z489,(R Z5699 u100 100),Z489,Z489⟩,⟨Z1833,(R Z7061 u35 35),Z1833,Z1833⟩,(R u124 (R u121 Z3047 121) 124),(R Z4739 u100 100)⟩,⟨⟨(R Z703 u94 94),Z6020,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u121 Z2112 121),(R Z7798 u35 35),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3548,Z4971⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z6440,Z1082,Z1082⟩,Z2407,(R Z4048 u127 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5597 u100 100) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,(R Z6785 u80 80),Z1553,Z1553⟩,Z2828,Z4542⟩,⟨⟨(R u28 Z552 28),Z5771,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1895,(R Z7220 u35 35),Z1895,Z1895⟩,Z3317,Z4796⟩,⟨⟨(R u71 Z751 71),Z6104,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2183 u122 122),Z3689,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z6516,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2491,Z4263⟩,⟨⟨(R u71 Z364 71),(R Z5624 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1623 28),Z6874,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u54 Z2882 54),(R Z4618 u127 127)⟩,⟨⟨Z587,(R (R Z5824 u114 114) u117 117),Z587,Z587⟩,⟨(R Z1974 u118 118),Z7340,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3378,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u65 Z843 65),Z6200,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2236,Z3741,(R Z5229 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5511,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1227 84),(R Z6636 u35 35),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2660,(R Z4418 u127 127)⟩,⟨⟨(R u65 Z431 65),Z5644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,(R Z6944 u80 80),Z1729,Z1729⟩,(R u121 Z2956 121),Z4662⟩,⟨⟨Z647,(R (R (R Z5859 u114 114) u117 117) u127 127),Z647,Z647⟩,⟨Z2052,(R Z7605 u35 35),Z2052,Z2052⟩,Z3469,Z4886⟩,⟨⟨(R u84 Z999 84),Z6276,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2275,Z3837,(R Z5279 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z6376 u35 35),Z1046,Z1046⟩,(R u126 Z2380 126),Z3999⟩,⟨⟨Z294,Z5563,Z294,Z294⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6744,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4486 u100 100)⟩,⟨⟨Z493,(R (R Z5706 u100 100) u127 127),Z493,Z493⟩,⟨Z1837,(R Z7080 u80 80),Z1837,Z1837⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z4773⟩,⟨⟨(R u7 Z710 7),(R Z6044 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2125 121),Z7808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3591,Z4984⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5378 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z6460,Z1105,Z1105⟩,(R (R Z2448 u103 103) u127 127),Z4089⟩,⟨⟨Z334,Z5608,Z334,Z334⟩,⟨(R u27 Z1560 27),(R Z6790 u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2836,Z4562⟩,⟨⟨(R u28 Z556 28),(R Z5790 u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z7265 u35 35),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z3321,(R Z4825 u127 127)⟩,⟨⟨Z771,Z6124,Z771,Z771⟩,(R Z2188 u122 122),Z3708,(R (R Z5046 u114 114) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5399 u117 117),Z88,Z88⟩,⟨Z1182,Z6572,Z1182,Z1182⟩,(R (R Z2506 u80 80) u128 128),Z4283⟩,⟨⟨Z387,(R Z5628 u117 117),Z387,Z387⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6892,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2910,(R Z4625 u114 114)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5829,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u7 Z1987 7),(R (R Z7437 u35 35) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3386,Z4856⟩,⟨⟨Z864,Z6220,Z864,Z864⟩,Z2240,Z3759,Z5239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5515 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6652 u35 35),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2666,Z4431⟩,⟨⟨Z456,(R Z5651 u127 127),Z456,Z456⟩,⟨(R Z1760 u100 100),Z6976,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2960 121),(R Z4674 u114 114)⟩,⟨⟨Z652,Z5968,Z652,Z652⟩,⟨Z2070,Z7657,Z2070,Z2070⟩,Z3488,Z4923⟩,⟨⟨(R u84 Z1006 84),(R Z6296 u80 80),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u124 Z2284 124),Z3861,(R Z5288 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5353 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z6400,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u126 Z2388 126),Z4014⟩,⟨⟨Z298,(R (R Z5576 u114 114) u127 127),Z298,Z298⟩,⟨(R (R Z1470 u30 30) u61 61),Z6756,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R Z543 u91 91),(R (R Z5739 u114 114) u117 117),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1873,(R Z7153 u35 35),Z1873,Z1873⟩,(R u126 (R u121 Z3157 121) 126),(R Z4780 u117 117)⟩,⟨⟨(R u7 Z720 7),Z6060,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z2160 u58 58),(R Z7824 u35 35),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3610,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5383,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6476,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2453 u103 103) u127 127),(R Z4206 u100 100)⟩,⟨⟨(R u7 Z339 7),(R Z5613 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z6856 u35 35),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,Z2843,Z4578⟩,⟨⟨(R u28 Z562 28),(R Z5802 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u54 Z1927 54),(R Z7276 u35 35),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3333,Z4831⟩,⟨⟨Z780,Z6160,Z780,Z780⟩,(R Z2210 u35 35),Z3716,Z5198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5407 u114 114) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1206,Z6588,Z1206,Z1206⟩,(R u54 Z2567 54),Z4371⟩,⟨⟨(R u1 Z404 1),Z5633,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1692 65),Z6920,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2925 u118 118) u128 128),(R Z4636 u117 117)⟩,⟨⟨Z615,(R Z5836 u127 127),Z615,Z615⟩,⟨Z2030,(R (R Z7461 u35 35) u80 80),Z2030,Z2030⟩,Z3425,Z4876⟩,⟨⟨(R u84 Z901 84),Z6240,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2244,Z3786,(R Z5262 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5520 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),Z6668,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2678,Z4443⟩,⟨⟨Z476,(R Z5673 u100 100),Z476,Z476⟩,⟨(R (R Z1813 u100 100) u103 103),Z7014,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3018,(R Z4683 u114 114)⟩,⟨⟨Z663,Z5984,Z663,Z663⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z7769 u35 35),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3503,(R Z4931 u114 114)⟩,⟨⟨(R u84 Z1015 84),(R Z6316 u80 80),(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2310,Z3880,(R Z5300 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5336 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z6340 u80 80),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R Z2321 u61 61),Z3885⟩,⟨⟨Z267,(R Z5550 u127 127),Z267,Z267⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6700,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u54 Z2722 54),Z4458⟩,⟨⟨Z485,(R (R (R Z5694 u100 100) u114 114) u117 117),Z485,Z485⟩,⟨Z1830,(R Z7038 u80 80),Z1830,Z1830⟩,(R u57 (R u27 Z3033 27) 57),(R Z4711 u117 117)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6008,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u57 Z2089 57),(R Z7779 u35 35),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5365,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z6428,Z1077,Z1077⟩,Z2401,Z4038⟩,⟨⟨(R u7 Z317 7),(R Z5588 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1496 u94 94),Z6762,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2825,Z4528⟩,⟨⟨Z548,Z5765,Z548,Z548⟩,⟨Z1888,(R Z7199 u80 80),Z1888,Z1888⟩,(R (R Z3233 u61 61) u64 64),Z4792⟩,⟨⟨(R u71 Z746 71),Z6092,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2175,(R Z7830 u35 35),Z2175,Z2175⟩,Z3661,Z5029⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5391 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z6500,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2477 u46 46) u64 64),Z4234⟩,⟨⟨(R u7 Z344 7),Z5620,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1611 28),(R Z6865 u35 35),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4598 u114 114)⟩,⟨⟨Z574,Z5820,Z574,Z574⟩,⟨Z1963,(R Z7305 u80 80),Z1963,Z1963⟩,Z3372,(R Z4838 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6184,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2222,Z3733,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5414 u117 117) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1223,Z6608,Z1223,Z1223⟩,Z2645,Z4396⟩,⟨⟨(R u65 Z424 65),(R Z5640 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1723,(R Z6937 u80 80),Z1723,Z1723⟩,(R u57 Z2947 57),(R Z4651 u114 114)⟩,⟨⟨Z625,(R Z5846 u127 127),Z625,Z625⟩,⟨Z2044,(R Z7548 u35 35),Z2044,Z2044⟩,Z3446,(R Z4883 u114 114)⟩,⟨⟨(R Z940 u20 20),Z6264,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2269,Z3830,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5344,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z6356,Z1032,Z1032⟩,Z2345,Z3986⟩,⟨⟨Z289,Z5559,Z289,Z289⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6731,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,Z2738,(R Z4474 u100 100)⟩,⟨⟨Z490,(R (R Z5701 u100 100) u127 127),Z490,Z490⟩,⟨Z1834,Z7066,Z1834,Z1834⟩,(R u124 Z3105 124),(R Z4745 u114 114)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6028,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u121 Z2115 121),(R Z7799 u35 35),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3550,Z4976⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z6444,Z1088,Z1088⟩,Z2413,Z4058⟩,⟨⟨(R u71 Z324 71),Z5600,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u27 Z1554 27),(R (R Z6786 u35 35) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2829,(R Z4550 u127 127)⟩,⟨⟨Z553,(R (R Z5775 u114 114) u117 117),Z553,Z553⟩,⟨Z1897,Z7225,Z1897,Z1897⟩,Z3318,(R Z4798 u127 127)⟩,⟨⟨(R Z754 u80 80),Z6108,(R Z754 u80 80),(R Z754 u80 80)⟩,(R Z2185 u122 122),Z3691,Z5037⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5396 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),Z6524,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2503 u80 80) u128 128),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z366 71),Z5625,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6875,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2885,(R Z4619 u127 127)⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5825 u114 114),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1976 u118 118),Z7342,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3382,(R Z4846 u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z6208 u35 35),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2237,Z3754,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5512,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1228,(R Z6640 u35 35),Z1228,Z1228⟩,Z2661,(R Z4419 u127 127)⟩,⟨⟨Z440,(R Z5646 u127 127),Z440,Z440⟩,⟨Z1743,Z6965,Z1743,Z1743⟩,(R u121 Z2957 121),Z4663⟩,⟨⟨Z649,Z5956,Z649,Z649⟩,⟨Z2053,(R Z7614 u35 35),Z2053,Z2053⟩,Z3470,(R Z4888 u127 127)⟩,⟨⟨(R u84 Z1000 84),Z6284,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u124 Z2278 124),Z3839,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5348 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,Z6380,Z1047,Z1047⟩,(R u126 Z2382 126),(R Z4002 u100 100)⟩,⟨⟨Z295,(R Z5565 u127 127),Z295,Z295⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z6749 u80 80),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,(R u62 (R u54 Z2780 54) 62),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u27 Z503 27),Z5714,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1838,Z7109,Z1838,Z1838⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),Z4776⟩,⟨⟨(R u7 Z713 7),Z6048,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 Z2126 121),Z7810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3595,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z6464,Z1108,Z1108⟩,(R Z2449 u103 103),Z4091⟩,⟨⟨(R u7 Z335 7),Z5610,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u27 Z1566 27),(R Z6791 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2837,(R Z4566 u114 114)⟩,⟨⟨Z557,Z5793,Z557,Z557⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z7273 u35 35),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3322,(R Z4826 u100 100)⟩,⟨⟨Z774,Z6136,Z774,Z774⟩,Z2189,Z3712,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5400,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,(R Z6576 u35 35),Z1197,Z1197⟩,(R u57 Z2509 57),(R Z4310 u127 127)⟩,⟨⟨(R u1 Z389 1),Z5629,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z6894 u35 35),Z1659,Z1659⟩,Z2911,(R Z4627 u114 114)⟩,⟨⟨Z599,(R Z5831 u127 127),Z599,Z599⟩,⟨(R u7 Z1992 7),(R Z7440 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3388,(R Z4862 u114 114)⟩,⟨⟨Z882,Z6224,Z882,Z882⟩,Z2241,Z3760,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5516,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6656,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2667,Z4437⟩,⟨⟨Z459,(R Z5660 u100 100),Z459,Z459⟩,⟨(R (R Z1761 u100 100) u114 114),Z6986,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2962 121),(R Z4675 u114 114)⟩,⟨⟨Z653,(R Z5972 u80 80),Z653,Z653⟩,⟨Z2071,(R Z7698 u35 35),Z2071,Z2071⟩,Z3498,(R Z4925 u100 100)⟩,⟨⟨(R u84 Z1008 84),(R Z6300 u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u124 Z2287 124),Z3866,(R Z5292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5354 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z6404,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,(R u126 Z2390 126),Z4020⟩,⟨⟨(R u7 Z309 7),(R Z5577 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6757 u35 35),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u62 (R u54 Z2787 54) 62),Z4518⟩,⟨⟨(R Z544 u91 91),(R Z5740 u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1874,(R Z7193 u80 80),Z1874,Z1874⟩,(R u126 Z3198 126),Z4786⟩,⟨⟨(R u7 Z722 7),Z6068,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7825 u35 35),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3613,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5384 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6480,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2454,Z4218⟩,⟨⟨(R u7 Z340 7),Z5614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6858,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,Z2850,(R Z4586 u127 127)⟩,⟨⟨(R u28 Z563 28),Z5808,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1928,Z7284,Z1928,Z1928⟩,Z3341,(R Z4832 u114 114)⟩,⟨⟨Z782,Z6168,Z782,Z782⟩,Z2212,Z3718,Z5199⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5408 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u20 20),Z6592,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2613,Z4380⟩,⟨⟨(R u1 Z405 1),Z5635,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1698 65),Z6923,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2926 u118 118) u128 128),(R Z4646 u127 127)⟩,⟨⟨Z618,(R (R Z5839 u114 114) u117 117),Z618,Z618⟩,⟨Z2035,(R Z7466 u80 80),Z2035,Z2035⟩,Z3427,(R Z4877 u114 114)⟩,⟨⟨(R u84 Z904 84),Z6244,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2246,Z3789,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5524 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),Z6672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u124 Z2697 124),(R Z4447 u114 114)⟩,⟨⟨Z478,(R (R Z5679 u100 100) u127 127),Z478,Z478⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7016 u35 35),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z3029 57),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5988,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z2079 u100 100) u103 103),Z7772,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3505,(R Z4933 u117 117)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R Z6324 u35 35) u80 80),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R (R Z2316 u46 46) u61 61),Z3881,(R (R Z5302 u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5340 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z6344 u80 80),Z1023,Z1023⟩,Z2334,(R Z3927 u100 100)⟩,⟨⟨Z268,Z5551,Z268,Z268⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6704,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u54 Z2723 54),(R Z4467 u127 127)⟩,⟨⟨Z486,(R (R Z5695 u100 100) u114 114),Z486,Z486⟩,⟨Z1831,(R Z7046 u35 35),Z1831,Z1831⟩,(R u57 (R u27 Z3034 27) 57),(R Z4727 u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6012,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u57 Z2093 57),(R Z7780 u35 35),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3545,Z4966⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5369 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z6432,Z1079,Z1079⟩,Z2402,(R Z4046 u127 127)⟩,⟨⟨(R u71 Z318 71),(R (R Z5592 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1498 u94 94),(R Z6780 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2826,(R Z4531 u114 114)⟩,⟨⟨(R u28 Z549 28),(R Z5767 u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1893,(R Z7200 u80 80),Z1893,Z1893⟩,(R (R Z3234 u61 61) u64 64),(R Z4793 u114 114)⟩,⟨⟨(R u71 Z748 71),Z6096,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2177,Z7844,Z2177,Z2177⟩,Z3663,Z5031⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5392,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z6508 u35 35),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2480 u46 46) u64 64),(R Z4240 u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z5621 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1612 28),(R Z6866 u35 35),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4607 u117 117)⟩,⟨⟨Z576,(R Z5822 u127 127),Z576,Z576⟩,⟨Z1968,Z7334,Z1968,Z1968⟩,Z3373,(R Z4840 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6188,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2224,Z3735,Z5222⟩⟩,⟨⟨⟨Z163,(R Z5416 u127 127),Z163,Z163⟩,⟨Z1224,Z6628,Z1224,Z1224⟩,Z2646,(R Z4406 u117 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z5642 u114 114) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1724,(R (R Z6939 u35 35) u80 80),Z1724,Z1724⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4654⟩,⟨⟨Z628,(R Z5851 u127 127),Z628,Z628⟩,⟨Z2047,(R Z7598 u35 35),Z2047,Z2047⟩,Z3451,Z4884⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z6268 u35 35),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R u124 Z2271 124),Z3833,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5345,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,Z6360,Z1038,Z1038⟩,Z2346,Z3996⟩,⟨⟨Z292,Z5561,Z292,Z292⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z6733 u80 80),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,(R Z2745 u61 61),(R Z4478 u100 100)⟩,⟨⟨Z491,(R (R Z5702 u100 100) u117 117),Z491,Z491⟩,⟨Z1835,(R Z7073 u80 80),Z1835,Z1835⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128),Z4768⟩,⟨⟨Z705,Z6036,Z705,Z705⟩,⟨(R u121 Z2117 121),(R Z7800 u35 35),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3570,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5376 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1089 54),Z6448,(R u54 Z1089 54),(R u54 Z1089 54)⟩,Z2425,Z4071⟩,⟨⟨(R u71 Z327 71),Z5601,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1557,(R Z6788 u80 80),Z1557,Z1557⟩,Z2830,(R Z4551 u127 127)⟩,⟨⟨(R u28 Z554 28),(R (R Z5778 u114 114) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1902,(R Z7258 u35 35),Z1902,Z1902⟩,Z3319,Z4813⟩,⟨⟨Z765,Z6116,Z765,Z765⟩,(R Z2186 u122 122),Z3696,Z5039⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5397 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),Z6528,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2504 u80 80) u128 128),Z4274⟩,⟨⟨(R u71 Z367 71),(R Z5626 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6876,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2888,Z4623⟩,⟨⟨(R Z594 u80 80),(R (R Z5827 u114 114) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u7 Z1981 7),Z7375,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6212,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2238,Z3756,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5513,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1232 u87 87),(R Z6644 u35 35),(R Z1232 u87 87),(R Z1232 u87 87)⟩,Z2663,(R Z4420 u127 127)⟩,⟨⟨Z452,(R Z5647 u117 117),Z452,Z452⟩,⟨Z1756,Z6973,Z1756,Z1756⟩,(R u121 Z2958 121),(R Z4670 u127 127)⟩,⟨⟨Z650,Z5960,Z650,Z650⟩,⟨Z2054,(R Z7615 u35 35),Z2054,Z2054⟩,Z3471,(R Z4891 u114 114)⟩,⟨⟨(R u84 Z1002 84),Z6288,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u124 Z2280 124),Z3840,(R Z5281 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5349,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,Z6392,Z1049,Z1049⟩,(R u126 Z2384 126),Z4006⟩,⟨⟨Z296,(R Z5571 u127 127),Z296,Z296⟩,⟨(R u28 (R u27 Z1400 27) 28),Z6751,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4494 u100 100)⟩,⟨⟨Z515,(R Z5732 u114 114),Z515,Z515⟩,⟨(R Z1839 u35 35),(R Z7145 u35 35),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z4777⟩,⟨⟨(R u7 Z716 7),Z6052,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7813,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3596,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5381 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z6468 u35 35),Z1114,Z1114⟩,(R (R Z2451 u103 103) u127 127),(R Z4119 u127 127)⟩,⟨⟨(R u7 Z336 7),(R Z5611 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1569,(R Z6811 u35 35),Z1569,Z1569⟩,Z2839,(R Z4567 u114 114)⟩,⟨⟨(R u28 Z558 28),(R Z5795 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z7274 u35 35),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3324,Z4828⟩,⟨⟨Z777,(R Z6144 u35 35),Z777,Z777⟩,Z2190,Z3713,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5404 u114 114) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),Z6580,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u57 Z2518 57),(R Z4311 u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z5631 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z6899,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2914,(R Z4634 u117 117)⟩,⟨⟨Z606,(R Z5832 u117 117),Z606,Z606⟩,⟨(R u7 Z1993 7),(R (R Z7454 u35 35) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3390,Z4868⟩,⟨⟨(R Z887 u20 20),Z6232,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2242,Z3762,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5517 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6660,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,Z2669,Z4439⟩,⟨⟨Z469,(R Z5669 u100 100),Z469,Z469⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7002 u35 35),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2963 121),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z654,Z5976,Z654,Z654⟩,⟨Z2072,Z7701,Z2072,Z2072⟩,Z3500,Z4928⟩,⟨⟨(R u84 Z1009 84),(R Z6304 u80 80),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R Z2290 u100 100),Z3868,(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5356 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u117 117),Z6408,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u126 Z2391 126),Z4022⟩,⟨⟨(R u7 Z310 7),(R Z5580 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6759,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u62 (R u54 Z2789 54) 62),Z4523⟩,⟨⟨(R Z545 u91 91),(R Z5747 u117 117),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1876,(R Z7194 u80 80),Z1876,Z1876⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z4788⟩,⟨⟨(R u7 Z725 7),(R Z6076 u35 35),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7827 u35 35),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3620,Z5018⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6484,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2459,Z4221⟩,⟨⟨(R u7 Z341 7),(R Z5616 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6859,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4587 u127 127)⟩,⟨⟨Z564,(R Z5815 u127 127),Z564,Z564⟩,⟨Z1951,(R Z7295 u80 80),Z1951,Z1951⟩,Z3351,Z4833⟩,⟨⟨Z783,Z6172,Z783,Z783⟩,(R Z2213 u35 35),Z3719,Z5200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5409,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),Z6596,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2620,Z4390⟩,⟨⟨(R u65 Z415 65),(R Z5637 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,(R Z6925 u35 35),Z1706,Z1706⟩,(R (R Z2928 u118 118) u128 128),(R Z4647 u127 127)⟩,⟨⟨Z620,(R Z5840 u114 114),Z620,Z620⟩,⟨Z2038,(R (R Z7470 u35 35) u80 80),Z2038,Z2038⟩,Z3441,Z4878⟩,⟨⟨(R Z915 u114 114),Z6248,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2247,Z3808,Z5265⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5531 u100 100) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),Z6680,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u84 Z2699 84),(R Z4453 u117 117)⟩,⟨⟨Z480,(R Z5680 u100 100),Z480,Z480⟩,⟨(R (R Z1816 u100 100) u103 103),Z7022,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u57 Z3030 57),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5996,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z2081 u100 100) u103 103),Z7774,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3517,Z4939⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z6328 u80 80),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R (R Z2318 u46 46) u61 61),Z3882,(R Z5307 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5342,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R Z6348 u80 80),Z1025,Z1025⟩,Z2336,Z3974⟩,⟨⟨Z269,Z5556,Z269,Z269⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6708,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u54 Z2729 54),(R Z4468 u127 127)⟩,⟨⟨Z488,(R (R Z5698 u100 100) u117 117),Z488,Z488⟩,⟨Z1832,Z7059,Z1832,Z1832⟩,(R u124 (R u121 Z3046 121) 124),Z4735⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6016,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u57 Z2095 57),Z7795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3547,Z4968⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1080 54),Z6436,(R u54 Z1080 54),(R u54 Z1080 54)⟩,Z2404,(R Z4047 u127 127)⟩,⟨⟨(R u71 Z319 71),(R (R Z5594 u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1499,(R Z6784 u80 80),Z1499,Z1499⟩,Z2827,(R Z4539 u117 117)⟩,⟨⟨Z551,(R Z5768 u114 114),Z551,Z551⟩,⟨Z1894,Z7207,Z1894,Z1894⟩,(R (R Z3235 u61 61) u64 64),(R Z4795 u117 117)⟩,⟨⟨(R u71 Z749 71),Z6100,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2180,Z3666,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5393 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),Z6512,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2485,Z4259⟩,⟨⟨(R u71 Z363 71),Z5622,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R Z6867 u35 35),Z1614,Z1614⟩,Z2878,Z4610⟩,⟨⟨Z581,(R Z5823 u114 114),Z581,Z581⟩,⟨(R Z1971 u118 118),Z7338,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3375,(R Z4842 u100 100)⟩,⟨⟨(R u65 Z840 65),Z6192,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2233,Z3739,Z5227⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5509 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1226 84),(R Z6632 u35 35),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2658,(R Z4408 u117 117)⟩,⟨⟨(R u65 Z428 65),(R Z5643 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1726,(R Z6940 u80 80),Z1726,Z1726⟩,(R u121 Z2954 121),(R Z4659 u117 117)⟩,⟨⟨Z646,(R (R Z5857 u114 114) u117 117),Z646,Z646⟩,⟨Z2048,Z7603,Z2048,Z2048⟩,Z3458,(R Z4885 u117 117)⟩,⟨⟨(R u84 Z997 84),Z6272,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u124 Z2274 124),Z3835,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5346 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1044,Z6368,Z1044,Z1044⟩,(R u126 Z2377 126),Z3998⟩,⟨⟨Z293,(R Z5562 u117 117),Z293,Z293⟩,⟨(R u27 Z1358 27),(R Z6741 u35 35),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4482 u100 100)⟩,⟨⟨Z492,(R (R (R Z5704 u100 100) u117 117) u127 127),Z492,Z492⟩,⟨Z1836,(R (R Z7075 u35 35) u80 80),Z1836,Z1836⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z4771⟩,⟨⟨(R u7 Z707 7),Z6040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2121 121),(R Z7801 u35 35),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3589,Z4983⟩⟩,⟨⟨⟨Z35,Z5377,Z35,Z35⟩,⟨Z1103,Z6452,Z1103,Z1103⟩,Z2427,Z4082⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z5602 u114 114),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u27 Z1558 27),(R Z6789 u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2833,(R Z4552 u127 127)⟩,⟨⟨Z555,Z5789,Z555,Z555⟩,⟨(R Z1919 u103 103),Z7263,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3320,Z4819⟩,⟨⟨Z770,Z6120,Z770,Z770⟩,(R Z2187 u122 122),Z3707,(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5398,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),Z6532,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2505 u80 80) u128 128),Z4278⟩,⟨⟨(R u71 Z370 71),Z5627,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6879,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2897,Z4624⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5828 u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u7 Z1986 7),(R Z7425 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385,(R Z4853 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6216,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2239,Z3758,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z194,Z5514,Z194,Z194⟩,⟨Z1235,(R Z6648 u35 35),Z1235,Z1235⟩,Z2665,Z4427⟩,⟨⟨Z453,(R (R Z5649 u117 117) u127 127),Z453,Z453⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6975 u35 35),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2959 121),(R Z4671 u127 127)⟩,⟨⟨Z651,Z5964,Z651,Z651⟩,⟨Z2055,Z7655,Z2055,Z2055⟩,Z3472,(R Z4894 u117 117)⟩,⟨⟨(R u84 Z1003 84),Z6292,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2281,Z3854,(R Z5286 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5351 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,Z6396,Z1054,Z1054⟩,(R u126 Z2386 126),Z4010⟩,⟨⟨Z297,(R (R Z5573 u114 114) u117 117),Z297,Z297⟩,⟨Z1461,Z6755,Z1461,Z1461⟩,(R u62 (R u54 Z2783 54) 62),(R Z4502 u100 100)⟩,⟨⟨(R Z540 u91 91),Z5735,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1871,Z7150,Z1871,Z1871⟩,(R u126 (R u121 Z3156 121) 126),(R Z4778 u114 114)⟩,⟨⟨(R u7 Z719 7),Z6056,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7823 u35 35),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3609,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6472,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2452 u103 103) u127 127),Z4200⟩,⟨⟨(R u7 Z338 7),Z5612,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1577,(R Z6849 u35 35),Z1577,Z1577⟩,Z2840,(R Z4575 u117 117)⟩,⟨⟨(R u28 Z560 28),Z5799,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1924,(R Z7275 u35 35),Z1924,Z1924⟩,Z3326,Z4830⟩,⟨⟨Z779,Z6148,Z779,Z779⟩,Z2196,Z3715,(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5405 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),Z6584,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u54 Z2566 54),Z4369⟩,⟨⟨(R u1 Z398 1),(R Z5632 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1689 65),Z6911,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2923,(R Z4635 u117 117)⟩,⟨⟨Z609,(R (R Z5834 u117 117) u127 127),Z609,Z609⟩,⟨(R u7 Z1997 7),(R Z7457 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3422,Z4869⟩,⟨⟨(R u84 Z892 84),(R Z6236 u80 80),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2243,Z3763,(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5518,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),Z6664,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2672,Z4442⟩,⟨⟨Z472,(R Z5672 u100 100),Z472,Z472⟩,⟨(R (R Z1764 u100 100) u114 114),Z7003,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R (R u121 Z2964 121) u122 122),(R Z4682 u114 114)⟩,⟨⟨Z657,Z5980,Z657,Z657⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7714 u35 35),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3501,Z4929⟩,⟨⟨(R u84 Z1012 84),(R Z6308 u80 80),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2295,Z3875,(R (R Z5299 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5357 u100 100) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6416,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R u126 Z2393 126),Z4024⟩,⟨⟨(R u7 Z315 7),(R (R Z5583 u117 117) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1487,Z6760,Z1487,Z1487⟩,(R u62 (R u54 Z2790 54) 62),Z4524⟩,⟨⟨Z546,(R Z5751 u127 127),Z546,Z546⟩,⟨Z1879,(R Z7197 u80 80),Z1879,Z1879⟩,Z3231,Z4789⟩,⟨⟨(R u71 Z742 71),Z6080,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2167,(R Z7828 u35 35),Z2167,Z2167⟩,Z3653,Z5021⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5386 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z6488,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2463,Z4224⟩,⟨⟨(R u7 Z342 7),Z5617,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6861,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4590⟩,⟨⟨(R u28 Z565 28),(R Z5817 u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1952,(R Z7298 u80 80),Z1952,Z1952⟩,Z3352,Z4835⟩,⟨⟨Z811,(R Z6176 u80 80),Z811,Z811⟩,(R Z2214 u35 35),Z3721,Z5201⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5411 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1220 84),Z6600,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2634 u35 35),Z4391⟩,⟨⟨(R u65 Z418 65),(R Z5638 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,Z6926,Z1712,Z1712⟩,(R Z2929 u128 128),(R Z4648 u127 127)⟩,⟨⟨Z621,(R Z5843 u117 117),Z621,Z621⟩,⟨Z2041,(R (R Z7472 u35 35) u80 80),Z2041,Z2041⟩,Z3443,Z4880⟩,⟨⟨(R u27 Z932 27),Z6252,(R u27 Z932 27),(R u27 Z932 27)⟩,Z2253,Z3823,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5534,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1302 28),Z6684,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u124 (R u84 Z2701 84) 124),(R Z4455 u117 117)⟩,⟨⟨Z482,(R (R Z5686 u100 100) u127 127),Z482,Z482⟩,⟨(R Z1817 u103 103),Z7024,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 (R u27 Z3031 27) 57),(R Z4695 u117 117)⟩,⟨⟨Z683,Z6000,Z683,Z683⟩,⟨Z2083,(R Z7777 u35 35),Z2083,Z2083⟩,Z3519,(R Z4946 u114 114)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z6332 u80 80),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R (R Z2319 u46 46) u61 61),Z3883,(R (R Z5309 u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22145 ok22145)
