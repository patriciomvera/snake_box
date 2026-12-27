import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s37768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 128649974824984) (lf 15235080355) (lf 15235080355)) (node (lf 1613961) (lf 1144034160575987798) (lf 1613961) (lf 1613961)) (node (lf 13503584176538449985582) (lf 1103503967784779846) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9740061023700435124228) (lf 5771689995) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532857727317475340) (lf 1008900880973791272) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 8781316788803793485836) (lf 2056413) (lf 2056413))) (node (node (lf 14027202705) (lf 1053958870366240852) (lf 14027202705) (lf 14027202705)) (node (lf 2523156) (lf 864785693166534700) (lf 2523156) (lf 2523156)) (node (lf 122610379350171) (lf 1103490770423824406) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 972878684648833046) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 85768618082328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 100062404050998) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 1103503965637296166) (lf 15101305049) (lf 15101305049)) (node (lf 3342663) (lf 8191291226307494019142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 11074289796) (lf 1144000075715117084) (lf 11074289796) (lf 11074289796)) (node (lf 1053955576127045770) (lf 1008926171352268890) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941713) (lf 1130534363252768862) (lf 1941713) (lf 1941713))) (node (node (lf 3020136461) (lf 981879286095626284) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 981890277923356712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132995510293) (lf 1130493675819008012) (lf 51132995510293) (lf 51132995510293)) (node (lf 1720444884026638398) (lf 1071957875780075532) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7748434236364146507923) (lf 8053768203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8265123224305089069100) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321693) (lf 138001058578458) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 7453232293481722200100) (lf 3162407) (lf 3162407))) (node (node (lf 12684861589) (lf 1008900880973791256) (lf 12684861589) (lf 12684861589)) (node (lf 5033730115) (lf 105559962075200) (lf 5033730115) (lf 5033730115)) (node (lf 1603340847750594596) (lf 134702523875376) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3178841))) (node (node (node (lf 2483101701) (lf 123154631229464) (lf 2483101701) (lf 2483101701)) (node (lf 100067236438150) (lf 8265096193911231774748) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436465227) (lf 1053965466160939104) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8191093033839028895752) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 981884783385329718) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 128649974693928) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1130534357749841932) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 123154631262304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627486654490) (lf 9371999926323713490988) (lf 172627486654490) (lf 172627486654490)) (node (lf 69825364451415) (lf 134702523777060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 8191246171619522560036) (lf 3244337) (lf 3244337))) (node (node (lf 1564831) (lf 105559827677208) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 1144019866924924992) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 134702926594110) (lf 61030076801067) (lf 61030076801067)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 981870490002604060) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 8781623031379431981064) (lf 8523800663) (lf 8523800663))) (node (node (lf 7600842271574581133446) (lf 105562176798784) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 139646433263656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 1130517865612050452) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 7969876226739257507860) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346069) (lf 8053899275) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 100062269718582) (lf 8523341855) (lf 8523341855)) (node (lf 1144037465621479582) (lf 1130496976098770982) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875))) (node (node (lf 123155906789520) (lf 128649974693912) (lf 123155906789520) (lf 123155906789520)) (node (lf 113263053914246) (lf 1008922872817385556) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941613) (lf 1130512370872401982) (lf 1941613) (lf 1941613)) (lf 3309935)))) (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 2751766563) (lf 1144042956669141016) (lf 2751766563) (lf 2751766563)) (node (lf 1777801) (lf 1144037459110920278) (lf 1777801) (lf 1777801)) (node (lf 16040943823) (lf 1103500669518282826) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 9328951336) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 94566053412904) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 1103496267042521096) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 7674521151578461880332) (lf 2007229) (lf 2007229))) (node (node (lf 5570207763) (lf 1144030862645379156) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 9371810775139363586092) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1103496267982045206) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7674728322658879438870) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 100059182333976) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 1053942375477198902) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 1335431) (lf 9060679691) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 774704904525938716) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436432453) (lf 1144034160576069722) (lf 5436432453) (lf 5436432453)) (node (lf 130857723101360) (lf 7674476113383164837896) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 6346382602072256233604) (lf 94567060521004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 105561169854504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429617172) (lf 1103478675124649996) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203773386943) (lf 7969930265536739541004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190542357) (lf 1008926172627337306) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 981879284820557868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 1130514567479771162) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 828755800930730020) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 864791188308672536) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 981890278594658368) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365607) (lf 1103489672657010736) (lf 61029808365607) (lf 61029808365607)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 6845300747) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 9371900838335818137628) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 139646433280100) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 855785093397463048) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 100064887078966) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 119853479051304) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 123154362990688) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 105784551419033653416149022) (lf 1103489671851704356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 882806693175001126) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 116554004594712) (lf 14966579355) (lf 14966579355)) (node (lf 6778691653) (lf 1008922871206690900) (lf 6778691653) (lf 6778691653)) (node (lf 13355938164705535279146) (lf 138001998348358) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506533))) (node (node (node (lf 319495) (lf 85768752300043) (lf 319495) (lf 319495)) (node (lf 1053936882281627786) (lf 1053928081826021404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1130493675550572552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 105561169854475) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 128650914381864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272277) (lf 1103472078725873686) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 8191327227616722354196) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 128651921129578) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117047) (lf 1144014369366655030) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 138001058676774) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 123158188490896) (lf 119853479051288) (lf 123158188490896) (lf 123158188490896)) (node (lf 13356277897) (lf 116556286427220) (lf 13356277897) (lf 13356277897)) (node (lf 893029) (lf 1130522266477199422) (lf 893029) (lf 893029)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 2751766533) (lf 864776894657396764) (lf 2751766533) (lf 2751766533)) (node (lf 6107521091) (lf 139646433263702) (lf 6107521091) (lf 6107521091)) (node (lf 140203773485263) (lf 1103500669920936016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 614411) (lf 128652189450280) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 1008906378532012072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 1126034063100707004) (lf 6125057699778824273932) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10403094675) (lf 123154362794070) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362191382) (lf 954857687056285740) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9224371956382669815962) (lf 1130525562327777302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 8191327228716233981974) (lf 3293467) (lf 3293467))) (node (node (lf 10478164980977407000588) (lf 123151745089560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575601) (lf 9371999931821271629878) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 1103489672254357546) (lf 7181492323) (lf 7181492323)) (lf 3293521))) (node (node (node (lf 1597579) (lf 94567328481304) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 819740900799725596) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241738821) (lf 1053962167626055770) (lf 6241738821) (lf 6241738821)) (node (lf 203417570787410) (lf 828743704423596040) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 774704907278172292) (lf 94566053412875) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 116555078336552) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 1130507969470382092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555359906676926) (lf 7453160227091591118868) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5704425477) (lf 1053962168901124186) (lf 5704425477) (lf 5704425477)) (node (lf 12886417590) (lf 94564845912108) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 1130525562596212762) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 7010555471708161441828) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 100062269456408) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 9371927879724791709760) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 1130514568956166192) (lf 65427854647335) (lf 65427854647335)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 139647037456408) (lf 10000343173) (lf 10000343173)) (node (lf 58827026571307) (lf 85769960734748) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 128650914381926) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 999900281473581064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 1053942377691824182) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1144034160575987752) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 1103478675661520916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7969759133148945661972) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 6845923339) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592303) (lf 9371810780636921724982) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862875) (lf 1130514568150859812) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359031) (lf 972878685722574886) (lf 3359031) (lf 3359031))) (node (node (lf 12953313437) (lf 116555078336536) (lf 12953313437) (lf 12953313437)) (node (lf 116561454579844) (lf 116556286312532) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 138002669437008) (lf 131407411962059) (lf 131407411962059)) (lf 3391851))) (node (node (node (lf 1368199) (lf 94567060045864) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 85769960865820) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513262256791076880) (lf 1130496974085505032) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 981901276328181844) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 8043600165833586163756) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 1130496975025029142) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 50029859659795) (lf 139646433427463) (lf 50029859659795) (lf 50029859659795)) (node (lf 140200551833759) (lf 8634058111277509328950) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 1103490771497566246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 972886383511928902) (lf 3522881) (lf 3522881))) (node (node (lf 2886000675) (lf 123152148201496) (lf 2886000675) (lf 2886000675)) (node (lf 1777863) (lf 1053958869091172436) (lf 1777863) (lf 1777863)) (node (lf 15906726061) (lf 1103492972534120516) (lf 15906726061) (lf 15906726061)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1008892084880736284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 128650914381910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960177) (lf 1103503968992739416) (lf 16040960177) (lf 16040960177))) (node (node (lf 1663115) (lf 139647037456424) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 100063611633704) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 1130484879725854732) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438225983) (lf 882806691430170636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 9060532310) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 94564711579692) (lf 101717107859607) (lf 101717107859607)) (node (lf 761947) (lf 1130494776270176282) (lf 761947) (lf 761947)) (node (lf 3440925) (lf 828753601236353050) (lf 3440925) (lf 3440925))) (node (node (lf 12684861595) (lf 8053391384) (lf 12684861595) (lf 12684861595)) (node (lf 12953526449) (lf 954868680964603968) (lf 12953526449) (lf 12953526449)) (node (lf 128658095751330) (lf 1130517867088445482) (lf 128658095751330) (lf 128658095751330)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 116557561364504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 8633941003393546321948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6241787917) (lf 1053965465221365856) (lf 6241787917) (lf 6241787917)) (node (lf 2007251) (lf 7453160220494521352200) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 954863185621057590) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 119852807929896) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 6493992585651732906004) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 1144034160575987719) (lf 85771907383428) (lf 85771907383428)) (node (lf 1573049) (lf 1053936877919060012) (lf 1573049) (lf 1573049)) (node (lf 69825498701915) (lf 1103475378200330276) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 909828290805055524) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 954868679756480536) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1053947873035321408) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084363) (lf 1103503966308384816) (lf 61030211084363) (lf 61030211084363)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 819740903416971292) (lf 11074117765) (lf 11074117765)) (node (lf 7181000739) (lf 8634058096983858167836) (lf 7181000739) (lf 7181000739)) (node (lf 14966989007) (lf 1130480481410842632) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 8191246156226359771144) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 954868683179196480) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 123153356161064) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348761) (lf 1130507970007253012) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 999900282278887444) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 139647037456484) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956087) (lf 8634031089679745056822) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 1103503965503078436) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391803) (lf 8191246172719034187814) (lf 3391803) (lf 3391803))) (node (node (lf 15100780689) (lf 119852807929880) (lf 15100780689) (lf 15100780689)) (node (lf 12027664488512300269574) (lf 981901273845153876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234498218) (lf 138003608961118) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3162479))) (node (node (node (lf 22541666164741) (lf 105562176487464) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926672416805) (lf 864785690750451752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712273) (lf 138001058430984) (lf 1712273) (lf 1712273)) (node (lf 2056411) (lf 7453151215494289850380) (lf 2056411) (lf 2056411))) (node (node (lf 1187977) (lf 116557561495636) (lf 1187977) (lf 1187977)) (node (lf 864788446912544912) (lf 9371765739143089799212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625000986) (lf 138001058545686) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 8191147084731138834454) (lf 3162391) (lf 3162391))) (node (node (lf 87421711769747) (lf 954848888546885656) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287591070) (lf 1008906378935009334) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321437) (lf 1103496269055787046) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 999917876880851032) (lf 3211591) (lf 3211591))) (node (node (lf 12013838499) (lf 6845923352) (lf 12013838499) (lf 12013838499)) (node (lf 1712325) (lf 119853479051350) (lf 1712325) (lf 1712325)) (node (lf 61030076833871) (lf 1130514570432561222) (lf 61030076833871) (lf 61030076833871)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 8053899288) (lf 12013887651) (lf 12013887651)) (node (lf 1777873) (lf 123152013983830) (lf 1777873) (lf 1777873)) (node (lf 13503584176538181550126) (lf 1130525565549002822) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9740061028098481635332) (lf 119855827861544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532859376786243596) (lf 94564711235624) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 1130512367248523272) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 5682272791614206427148) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 116557293224020) (lf 1204243) (lf 1204243)) (node (lf 20669825044) (lf 864785693300752428) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066955) (lf 1130512368188047382) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 999900282413105174) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 1053928081825431576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028272) (lf 1053942375477182518) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 1130525563401519142) (lf 15101305041) (lf 15101305041)) (node (lf 3162443) (lf 8191327255104513048646) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597573) (lf 116557292929035) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 7822194192156302082076) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173398212746) (lf 119853613351002) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941681) (lf 5460866824533992112136) (lf 1941681) (lf 1941681))) (node (node (lf 80999653353768227677749252) (lf 1008900883859898412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1008911876090232872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544200349672429731908) (lf 1130494775330652172) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310388959) (lf 7305793435686459179020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1220629) (lf 9329115222) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 981879283478380588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 1130507970409906202) (lf 761941) (lf 761941)) (node (lf 3211559) (lf 8191102056431446442020) (lf 3211559) (lf 3211559))) (node (node (lf 14832345237) (lf 94564711235608) (lf 14832345237) (lf 14832345237)) (node (lf 5570601027) (lf 1053947873035206720) (lf 5570601027) (lf 5570601027)) (node (lf 13134568224772871192612) (lf 138001058758704) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211609))) (node (node (node (lf 4630585349) (lf 9060515864) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 954848889621086236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 9371999954911015813216) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 981884783653765174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8053768232) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907527) (lf 1130485979774369812) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747780) (lf 123154362843232) (lf 116558702747780) (lf 116558702747780)) (node (lf 21072527386) (lf 1144008871808794668) (lf 21072527386) (lf 21072527386)) (node (lf 69825364451407) (lf 138001058660388) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873))) (node (node (lf 1826975) (lf 1053947873035026456) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 9371999937318829768768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 138001461477438) (lf 61030076604459) (lf 61030076604459)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1008892087766876188) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 1008892086491807772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 8781650052977196253192) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 105559961894923) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 128649974825000) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 1130525562193559572) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 8191246162823429537812) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 9329115238) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 100062403936310) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 1103478676869480486) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 1071957878195994672) (lf 3244351) (lf 3244351))) (node (node (lf 123158188507292) (lf 8053768216) (lf 123158188507292) (lf 123158188507292)) (node (lf 14027382981) (lf 9371954912317672259668) (lf 14027382981) (lf 14027382981)) (node (lf 7315742821) (lf 1130514569895690302) (lf 7315742821) (lf 7315742821)) (lf 3342703)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 6778298403) (lf 139646433427480) (lf 6778298403) (lf 6778298403)) (node (lf 972891882010476680) (lf 6845923414) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040943791) (lf 1130525565817438282) (lf 16040943791) (lf 16040943791))) (node (node (lf 106507) (lf 9060532264) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 1144008871808172072) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107586579) (lf 1130517864806744072) (lf 6107586579) (lf 6107586579)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 1144030862913814612) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 954857684774584364) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 1130517865746268182) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 116553870016536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575613) (lf 100063612026934) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 134702523826218) (lf 6913040483) (lf 6913040483)) (lf 3457357))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 774704905868115996) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787979) (lf 1053962166686498906) (lf 6241787979) (lf 6241787979)) (node (lf 974947) (lf 6051198663690790535176) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 94564845453323) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 116554004594728) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1130500272888872972) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678942) (lf 5682272796012252938260) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1677893637) (lf 119856096378970) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 1008900881242652716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 1130517866014703642) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 7010528450110397169700) (lf 3326247) (lf 3326247))) (node (node (lf 121506572181645) (lf 954863182198259736) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570650179) (lf 981890278728876096) (lf 5570650179) (lf 5570650179)) (node (lf 56631493189671) (lf 1103490772168654896) (lf 56631493189671) (lf 56631493189671)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 128649974185995) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 85768618557468) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 128650914381924) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 891813890416492552) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 100064618659894) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 119853613269032) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1103473178103300116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 123153356161035) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565801250972) (lf 864791190724673590) (lf 105565801250972) (lf 105565801250972)) (node (lf 105785658228184424664121374) (lf 1103490771363348516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473717) (lf 891813892429758502) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 981901273039798296) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 116554944135252) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355929156955920744490) (lf 134703731900490) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539301))) (node (node (node (lf 581639) (lf 1053928084040663068) (lf 581639) (lf 581639)) (node (lf 1053937981793255562) (lf 85769960849436) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 6124985642184786214924) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 1144019867529101376) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1144042956669141032) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034163412) (lf 1130493676490096662) (lf 15034163412) (lf 15034163412)) (node (lf 3244303) (lf 8781623037976501747732) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 128650914381835) (lf 1269787) (lf 1269787)) (node (lf 140200686117039) (lf 8265123229802647207990) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051161) (lf 1103486373450989606) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375425) (lf 909834889216999492) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 1053962166686400536) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 1144030862041186388) (lf 14564335815) (lf 14564335815)) (node (lf 7315693613) (lf 1130525565012131902) (lf 7315693613) (lf 7315693613)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 954848888546983964) (lf 6778331173) (lf 6778331173)) (node (lf 7181393995) (lf 128649974825046) (lf 7181393995) (lf 7181393995)) (node (lf 140203773485231) (lf 1103503968455868496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 9060679720) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 100062269456424) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 828752500785184780) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 9060515926) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1103512760656707606) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 8781623039076013375510) (lf 3326235) (lf 3326235))) (node (node (lf 1279072873654419468) (lf 6711214104) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557171377) (lf 954868679890862144) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 1130511270018580522) (lf 6913024067) (lf 6913024067)) (lf 3342673))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8633895967397272535068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033730061) (lf 9371999951612480929882) (lf 5033730061) (lf 5033730061)) (node (lf 2023669) (lf 6272568599774962565128) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 94567329103916) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1053958868151468072) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1103489670241091596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 8191029990041315360788) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 119855828107354) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 1053936877919043628) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 1130534358689366042) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7674638258362913259556) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1053942375476805656) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1008911876358930496) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1103496269726875696) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 85770966990876) (lf 11074084997) (lf 11074084997)) (node (lf 3020251171) (lf 8265123215508996046876) (lf 3020251171) (lf 3020251171)) (node (lf 7449862223) (lf 139646433427558) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7305793433487435923464) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 100064618807350) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 123152013983784) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 1130500273425743892) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 891813891221798932) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 9060679780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592287) (lf 954863182332723254) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195679) (lf 1103496268921569316) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408183) (lf 999900283486847014) (lf 3408183) (lf 3408183))) (node (node (lf 15100797085) (lf 1053958868151468056) (lf 15100797085) (lf 15100797085)) (node (lf 1630279) (lf 1144030862041071700) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 134704671424600) (lf 131407411962027) (lf 131407411962027)) (lf 3441003))) (node (node (node (lf 1630343) (lf 94560953106443) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1144000075715624988) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 1103478674856214536) (lf 1712335) (lf 1712335)) (node (lf 25233924184) (lf 7010429357724455305228) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187981) (lf 1008922873824018516) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 819749696892747820) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1103478675795738646) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773))) (node (node (lf 6107160603) (lf 139647037456504) (lf 6107160603) (lf 6107160603)) (node (lf 864796144030826654) (lf 981884782378696758) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 6644097059) (lf 1053965465221333016) (lf 6644097059) (lf 6644097059)) (node (lf 14564253833) (lf 9371999948313946046548) (lf 14564253833) (lf 14564253833)) (node (lf 1941677) (lf 1103496271069052996) (lf 1941677) (lf 1941677)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 94569074278532) (lf 85768618180636) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 1144042956669141078) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958097) (lf 1103512765085892696) (lf 1958097) (lf 1958097))) (node (node (lf 1155085) (lf 819749699509993516) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1144014369366392872) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 1130485979237498892) (lf 51132995625029) (lf 51132995625029)) (node (lf 1720444884563640414) (lf 891813890684928012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161207443) (lf 6845808651) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 94564845797420) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1130496975293464602) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 828755800259641370) (lf 3490077) (lf 3490077))) (node (node (lf 14832345243) (lf 139646432772120) (lf 14832345243) (lf 14832345243)) (node (lf 869299194305118384) (lf 954868682172563520) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 55531981545509) (lf 1130522265135022122) (lf 55531981545509) (lf 55531981545509)) (lf 3539285))) (node (node (node (lf 1089541) (lf 9060401176) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 864776898415689756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315529741) (lf 123153356193888) (lf 7315529741) (lf 7315529741)) (node (lf 2007219) (lf 8191029983444245594120) (lf 2007219) (lf 2007219))) (node (node (lf 385031) (lf 954863185889493046) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 123151745466408) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 1130517865075179532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 828752501322055700) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 1144034161180262490) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228210715) (lf 94566053888044) (lf 4228210715) (lf 4228210715)) (node (lf 53332690001999) (lf 1130496975964553252) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 972878685588357156) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 105558888153112) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 105561170149440) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084331) (lf 1130525564072607792) (lf 61030211084331) (lf 61030211084331)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 981870488727535644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1103463281693196296) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 7674755336560062316552) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 105562176667712) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 1144037459110920232) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882073) (lf 1103489670777962516) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 1071957876316946452) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 139647305891940) (lf 100066162565254) (lf 100066162565254)) (node (lf 4228309039) (lf 954863184614424630) (lf 4228309039) (lf 4228309039)) (node (lf 140202699612319) (lf 1130525563267301412) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 8191327237512327004198) (lf 3440955) (lf 3440955))) (node (node (lf 15101075613) (lf 123151745466392) (lf 15101075613) (lf 15101075613)) (node (lf 12027736546106338197510) (lf 981901275053113428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 134706147819630) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 116557292929064) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 954857684640038952) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206673) (lf 1103486371437723656) (lf 15101206673) (lf 15101206673)) (node (lf 893021) (lf 7674512144379207122956) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 116557293076564) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 12765561280206010400794) (lf 1103486372377247766) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211543) (lf 855785094336987158) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 85767678558232) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588483047582) (lf 8634085132875273601078) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025179345) (lf 1130517866820010022) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 1071978769453793374) (lf 3227975) (lf 3227975))) (node (node (lf 15235063971) (lf 128649974808600) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 119853613269078) (lf 14027366537) (lf 14027366537)) (node (lf 69826438324303) (lf 1103496271203270726) (lf 69826438324303) (lf 69826438324303)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 139646433280024) (lf 15235113123) (lf 15235113123)) (node (lf 14564335753) (lf 1053965465221333078) (lf 14564335753) (lf 14564335753)) (node (lf 110621361574202983892762670) (lf 1130534361642156102) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9740061028098951421958) (lf 123154362794024) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390292645) (lf 94564845453352) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 1103492968507588616) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 7231799293808627335180) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 116556286296075) (lf 1543675923) (lf 1543675923)) (node (lf 20669825044) (lf 8633941012189639344172) (lf 20669825044) (lf 20669825044)) (node (lf 122610245066907) (lf 1103492969447112726) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 1071957876451164182) (lf 3408153) (lf 3408153))) (node (node (lf 981870491076804746) (lf 85769960259608) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 21475369022) (lf 100063612010550) (lf 21475369022) (lf 21475369022)) (node (lf 15101272273) (lf 1130534359494672422) (lf 15101272273) (lf 15101272273)) (lf 3195211))) (node (node (node (lf 1138823) (lf 9060532235) (lf 1138823) (lf 1138823)) (node (lf 11544076420) (lf 8043555121041219354652) (lf 11544076420) (lf 11544076420)) (node (lf 1053962173196812426) (lf 1053962166686482522) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906513073) (lf 7231754255613330292744) (lf 15906513073) (lf 15906513073))) (node (node (lf 95118293082253) (lf 94567060504620) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 105559827677224) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200349672429731860) (lf 1103475376589717516) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310388927) (lf 7674737324360576057356) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946329107) (lf 139647037456470) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 981879283612598316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130511268944838682) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 8781397866791225835556) (lf 3227943) (lf 3227943))) (node (node (lf 12684861581) (lf 1053936877918584856) (lf 12684861581) (lf 12684861581)) (node (lf 5033746499) (lf 105561170034752) (lf 5033746499) (lf 5033746499)) (node (lf 1603340847750348836) (lf 1103486374122078256) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 9328951320) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8634031075386093895708) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 1144037459111116896) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7969759126551875895304) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 139646433148968) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1130488178797658132) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7969732111551181389844) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 123152148201483) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 864791189785149494) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451359) (lf 1103486373316771876) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 105561169854488) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1144019866925072448) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535475786) (lf 134703329247300) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613))) (node (node (node (lf 73735) (lf 85770967482396) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 9371954881531346681884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 1130488177992351752) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1053947874981527616) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8053899304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210438565912) (lf 1130534358286712852) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326221) (lf 7674755343157132083220) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 139647037456486) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 1053942375477067830) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621381278) (lf 1130500274633703462) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277119) (lf 8191327243009885143088) (lf 3277119) (lf 3277119))) (node (node (lf 1008911880251736208) (lf 139646433148952) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14564253893) (lf 116555078467668) (lf 14564253893) (lf 14564253893)) (node (lf 893035) (lf 1130517868430622782) (lf 893035) (lf 893035)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 3020234789) (lf 774704900767809564) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 128649974808662) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1103512764146368586) (lf 17114718415) (lf 17114718415))) (node (node (lf 221195) (lf 6845431819) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 864791188308672552) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 1103500665089097736) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 828747003226963980) (lf 1941693) (lf 1941693))) (node (node (lf 5570256915) (lf 119855827861590) (lf 5570256915) (lf 5570256915)) (node (lf 1396180759832092710) (lf 8043735273822407524396) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 9224371956933029609626) (lf 1103500666028621846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 7674755344256643710998) (lf 3244315) (lf 3244315))) (node (node (lf 1279072873654468628) (lf 5771690008) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389105) (lf 1144014369366786102) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 1204363) (lf 85771235328024) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 7084369465202851627036) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315529803) (lf 119854821326938) (lf 7315529803) (lf 7315529803)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1053936877918584843) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 134702523580428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678910) (lf 6272568606372032331796) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5704458261) (lf 119855827959898) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 8634085127377715462188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1103500666297057306) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 7453250307880231714852) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 100061329932312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644392003) (lf 8634058116775067467840) (lf 6644392003) (lf 6644392003)) (node (lf 65428391780391) (lf 1130512369932877872) (lf 65428391780391) (lf 65428391780391)) (lf 3473755))) (node (node (node (lf 4630814725) (lf 9060679704) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 85768752775196) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1144042956669141092) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 100062403674123) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1053962166686400552) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 1130494775867523092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 1144037459715145824) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 864791190858891318) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 1130512369127571492) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506485) (lf 909828290939273254) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 1008922871206674456) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 116555078352980) (lf 14295802051) (lf 14295802051)) (node (lf 131407546245323) (lf 138002266783818) (lf 131407546245323) (lf 131407546245323)) (lf 3457383))) (node (node (node (lf 1122439) (lf 85769960259595) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1144000075715608604) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 1130494775062216712) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161176) (lf 6272559594774731063308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 116557292945492) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 139646433427496) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1103473178237517846) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 828747003898052630) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 1144042957273284714) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117023) (lf 981884781036519478) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051153) (lf 1130507971215212582) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408193) (lf 936856486981271620) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 1144034160575987736) (lf 2617548835) (lf 2617548835)) (node (lf 1712327) (lf 116556286443604) (lf 1712327) (lf 1712327)) (node (lf 892973) (lf 1130534361105285182) (lf 892973) (lf 892973)) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 85767678656540) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 8053899350) (lf 58829979639883) (lf 58829979639883)) (node (lf 1144045712696787118) (lf 1130525566220091472) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269899) (lf 8053391371) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 100062403674152) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 69826975227999) (lf 828753600296828940) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161191059) (lf 6711590923) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 981879282807259180) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321755) (lf 1130534358420930582) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 8781650060673777647638) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 6845431832) (lf 10537361557) (lf 10537361557)) (node (lf 12953559225) (lf 8265096213702441074752) (lf 12953559225) (lf 12953559225)) (node (lf 15772442819) (lf 1130512369530224682) (lf 15772442819) (lf 15772442819)) (lf 3391829))) (node (node (node (lf 1597587) (lf 100064886702104) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9371765730346996776988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529797) (lf 1144034160576233562) (lf 7315529797) (lf 7315529797)) (node (lf 2056437) (lf 6493929528659879837704) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 864791193073483830) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 116556286296104) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1130512367516958732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 8781325800401094754324) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 119854821228555) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515702) (lf 94566053871660) (lf 1515702) (lf 1515702)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 882806693040783396) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 100063611633688) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1008911877701107776) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1130517867491098672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 981870487385358364) (lf 7181017131) (lf 7181017131)) (node (lf 14027448523) (lf 1144042956669255786) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 100064887242806) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 123152148201512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603545) (lf 134702523645972) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 936849887495585812) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 8053882891) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 8265096208204882935862) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862863) (lf 1130517866685792292) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 15101075615) (lf 116556286296088) (lf 15101075615) (lf 15101075615)) (node (lf 56630687883331) (lf 8265123246295321624660) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 138003206307928) (lf 131407411765419) (lf 131407411765419)) (lf 3457387))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 1053928082765594652) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 1130500272620437512) (lf 15101206735) (lf 15101206735)) (node (lf 2089211) (lf 7231790286609372577804) (lf 2089211) (lf 2089211))) (node (node (lf 11879456909) (lf 1008922874092453972) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 8633895976193365557292) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1130500273559961622) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 8191102048734865047574) (lf 3195157) (lf 3195157))) (node (node (lf 6107127827) (lf 85764591550488) (lf 6107127827) (lf 6107127827)) (node (lf 1144019871287656622) (lf 9371927874227233570870) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401323098192) (lf 1103492970520854566) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457347) (lf 1071965575314260038) (lf 3457347) (lf 3457347))) (node (node (lf 11208532131) (lf 123153356161048) (lf 11208532131) (lf 11208532131)) (node (lf 1630345) (lf 1144030862041350228) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 1103500669115629636) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 11544076450) (lf 1053928081825529884) (lf 11544076450) (lf 11544076450)) (node (lf 129207314768067) (lf 139646433427542) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958065) (lf 1130534362850115672) (lf 1958065) (lf 1958065))) (node (node (lf 3020038157) (lf 954857688331354156) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 954868679756480552) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076821) (lf 1130488178260787212) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884563640382) (lf 909828289194442764) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013756563) (lf 128652189450326) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 94566053756972) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321749) (lf 1130500273828397082) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 954857684640038936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1008911876090413120) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 1130525563669954602) (lf 59930162274341) (lf 59930162274341)) (lf 3359063))) (node (node (node (lf 872488965) (lf 119855827861528) (lf 872488965) (lf 872488965)) (node (lf 95668720124038) (lf 954848888681562140) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124504285399777292) (lf 1144037459110953056) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056439) (lf 8781325793804024987656) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 100064618528822) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 6711590952) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 1103500665357533196) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7231862348601457147924) (lf 3252619) (lf 3252619))) (node (node (lf 116558702747794) (lf 1144034161448697946) (lf 116558702747794) (lf 116558702747794)) (node (lf 21072691242) (lf 1144008871808647212) (lf 21072691242) (lf 21072691242)) (node (lf 69825498701911) (lf 1103478676735262756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 999900283352629284) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 981890277923356696) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 1144019866924908608) (lf 15235342531) (lf 15235342531)) (node (lf 59930564976683) (lf 1103512762401538096) (lf 59930564976683) (lf 59930564976683)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 954848892238331932) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 1008892085149630492) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 1130484879457419272) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7969903241739952013320) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 105559827677191) (lf 1695903) (lf 1695903)) (node (lf 26941055115281) (lf 128649974808616) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769429) (lf 1130512368053829652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7453367392674450538516) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 128649974824971) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 981884780365398070) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621479630) (lf 1130534359360454692) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3473723) (lf 909828291207708714) (lf 3473723) (lf 3473723))) (node (node (lf 15101075601) (lf 6711590936) (lf 15101075601) (lf 15101075601)) (node (lf 12027736550504854511622) (lf 1008922871475208276) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224435015574619766954) (lf 138004682702958) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3260783))) (node (node (node (lf 79790579942186610048679940) (lf 116553870016523) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 94563771711528) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 25502253148) (lf 7969660049559096819724) (lf 25502253148) (lf 25502253148))) (node (node (lf 1450129) (lf 116555078336523) (lf 1450129) (lf 1450129)) (node (lf 100067571941522) (lf 8043645201829859950636) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287405265141786) (lf 1130507970141470742) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 981870486713761816) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019320927797406) (lf 1008906380142968886) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321433) (lf 1103500667102363686) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 7674737355146901635140) (lf 3260743) (lf 3260743))) (node (node (lf 11476983971) (lf 8053882904) (lf 11476983971) (lf 11476983971)) (node (lf 1777861) (lf 1053962166686400598) (lf 1777861) (lf 1777861)) (node (lf 69826438291535) (lf 1130517868967493702) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 128650914381848) (lf 1351717) (lf 1351717)) (node (lf 1712265) (lf 123153356161110) (lf 1712265) (lf 1712265)) (node (lf 17114718443) (lf 1130517869235929162) (lf 17114718443) (lf 17114718443))) (node (node (lf 79174032212100) (lf 9060515880) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511147) (lf 1053936877918584872) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839151123) (lf 1130514566271811592) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 7453160222693544607756) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 116557561659476) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 864785694508711980) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1130514567211335702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 94560953106456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 1144014369366769718) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 1103478677137915946) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260747))) (node (node (node (lf 1204359) (lf 9329115143) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 8264916049926136627228) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058124478159274122) (lf 119854821310554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1712305) (lf 7453115184498247565320) (lf 1712305) (lf 1712305))) (node (node (lf 95118293049477) (lf 94567328940076) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 1053947873035026472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200348022960848916) (lf 1130496974353940492) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310257855) (lf 7969903243938975268876) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1946361877) (lf 139646433148939) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 8634058105779951190060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 1130512368456482842) (lf 761885) (lf 761885)) (node (lf 3260711) (lf 6494019616045590200356) (lf 3260711) (lf 3260711))) (node (node (lf 14832345229) (lf 94566053412888) (lf 14832345229) (lf 14832345229)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 1130507971886301232) (lf 61029808365639) (lf 61029808365639)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 9060532248) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 954848890963263516) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 8053899364) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 828759097586614280) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 100064618643510) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907479) (lf 1103472078591655956) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 8191093040436098662420) (lf 3449251) (lf 3449251))) (node (node (lf 47830433718291) (lf 1053965467436007520) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559197) (lf 8043645207327418089526) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 1130507971080994852) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 855785095410728998) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 1144019866924613656) (lf 12819095707) (lf 12819095707)) (node (lf 6778560579) (lf 981901273039814740) (lf 6778560579) (lf 6778560579)) (node (lf 13355938164705535475754) (lf 134703463465030) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457381))) (node (node (node (lf 188423) (lf 85771235917852) (lf 188423) (lf 188423)) (node (lf 1053937981860438154) (lf 85768752889884) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 105562176946240) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 139646433280040) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691900403601495457816) (lf 1130488178931875862) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3162383) (lf 7969903248337021779988) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853262868) (lf 139646433280011) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372703) (lf 100063611895862) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144036915530023070) (lf 134702523793446) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309887) (lf 972881985465417790) (lf 3309887) (lf 3309887))) (node (node (lf 123158188507280) (lf 1008926169741606936) (lf 123158188507280) (lf 123158188507280)) (node (lf 1630405) (lf 1053958868151599188) (lf 1630405) (lf 1630405)) (node (lf 7315742765) (lf 1103500668712976446) (lf 7315742765) (lf 7315742765)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 819740897712603164) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107553867) (lf 8053882966) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 1130534361910591562) (lf 17114718383) (lf 17114718383))) (node (node (lf 352267) (lf 128651921014824) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 7010456379322219577356) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 119856096297046) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759832092694) (lf 954857685714108460) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 9224362949183415074970) (lf 1103503964563554326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 7969903249436533407766) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873654468620) (lf 119852807553048) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575609) (lf 1053942376416755766) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 1130507971483648042) (lf 6778806339) (lf 6778806339)) (lf 3244369))) (node (node (node (lf 1335435) (lf 9060024344) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 819740899860201500) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432397) (lf 1144034160576086106) (lf 5436432397) (lf 5436432397)) (node (lf 811091) (lf 6493920521460625080328) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 1053936880133685292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 116554944118824) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406036) (lf 138001058463756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443547838) (lf 828744804740546580) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5704491029) (lf 119853613269003) (lf 5704491029) (lf 5704491029)) (node (lf 12886417590) (lf 1008900882584829996) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 1130522264061280282) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 981884780365135896) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 981890279936835648) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 1103492971191943216) (lf 61029808136231) (lf 61029808136231)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 8053260299) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 1053928081825906716) (lf 3154485291) (lf 3154485291)) (node (lf 6375989319) (lf 139646433427556) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 1053942377423388726) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 119854821228584) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1130496974890811412) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 828755799856988180) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 9060532324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592311) (lf 8633941017687197483062) (lf 4362592311) (lf 4362592311)) (node (lf 123710025195727) (lf 1103492970386636836) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 936849888703545382) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 116554944118808) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 1053958868151484500) (lf 14295801989) (lf 14295801989)) (node (lf 130307900137643) (lf 134704134553680) (lf 130307900137643) (lf 130307900137643)) (lf 3359083))) (node (node (node (lf 1237127) (lf 94560953106439) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1053928081826037788) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223377) (lf 1103475376321282056) (lf 6510223377) (lf 6510223377)) (node (lf 25233924214) (lf 6493920523659648335884) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 116557561380948) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 7084369473998944649260) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 1130494776001740822) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293455) (lf 828752501456273430) (lf 3293455) (lf 3293455))) (node (node (lf 6107144219) (lf 1144042957541720170) (lf 6107144219) (lf 6107144219)) (node (lf 140200551833775) (lf 981884781170737206) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 1103489671985922086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 936857586492899398) (lf 3440961) (lf 3440961))) (node (node (lf 2885984291) (lf 123152013983768) (lf 2885984291) (lf 2885984291)) (node (lf 14027382921) (lf 1144030862041202772) (lf 14027382921) (lf 14027382921)) (node (lf 1941739) (lf 1103490773510832196) (lf 1941739) (lf 1941739)) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 6778298373) (lf 981870486713860124) (lf 6778298373) (lf 6778298373)) (node (lf 58829979607107) (lf 139646433280086) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958125) (lf 1130534362313244752) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 9329115176) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1053942375476805672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 69826975227967) (lf 828755799320117260) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10403111059) (lf 9328951382) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1008900880974135340) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869909) (lf 1130493676758532122) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 828752501724708890) (lf 3391773) (lf 3391773))) (node (node (lf 10537361549) (lf 128649974317080) (lf 10537361549) (lf 10537361549)) (node (lf 12953559217) (lf 954868680830386240) (lf 12953559217) (lf 12953559217)) (node (lf 15772442787) (lf 1130514568553513002) (lf 15772442787) (lf 15772442787)) (lf 3424597))) (node (node (node (lf 1597603) (lf 116557292929048) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 864776897073512476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436383245) (lf 123152148234336) (lf 5436383245) (lf 5436383245)) (node (lf 2007267) (lf 828744803935240200) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 864791188308672523) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1144030862041055272) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 1103492968776024076) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 119856096542810) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 1144008871808630828) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034775) (lf 1130494776941264932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375405) (lf 891813892295540772) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 1144014369366392856) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 105559962189888) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 1103500667773452336) (lf 1925227) (lf 1925227)) (lf 3342687))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 981870487519576092) (lf 7181033515) (lf 7181033515)) (node (lf 14027448519) (lf 1103458883646619656) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 7674728314962298044424) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 1144014369970962486) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1053965465221333032) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 138001058529300) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 972878684514615316) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 9329115236) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211743) (lf 954863183272247350) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862815) (lf 1103500666968145956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359035) (lf 7305793449980110340134) (lf 3359035) (lf 3359035))) (node (node (lf 12953297041) (lf 1144030862041055256) (lf 12953297041) (lf 12953297041)) (node (lf 56630687948871) (lf 981901273710936148) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234498250) (lf 134705074077790) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539307))) (node (node (node (lf 22541129293829) (lf 100059182333963) (lf 22541129293829) (lf 22541129293829)) (node (lf 26941055082509) (lf 819749693805658152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843409) (lf 134702523547656) (lf 1843409) (lf 1843409)) (node (lf 2056427) (lf 7305577262904345001996) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 116557293060180) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 819749698234925100) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955625001034) (lf 134702523662358) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 7969759134248457289750) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 819740897712504856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 1008906378800791606) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212121) (lf 1130514568285077542) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439))) (node (node (lf 11476967587) (lf 1144037459110920216) (lf 11476967587) (lf 11476967587)) (node (lf 14564335813) (lf 1008926169741606998) (lf 14564335813) (lf 14564335813)) (node (lf 69826438324327) (lf 1103512763743715396) (lf 69826438324327) (lf 69826438324327)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 9059893259) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 85769960357916) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982089117834) (lf 1008926170010091610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 1103512765488545886) (lf 16040730801) (lf 16040730801))) (node (node (lf 3020005381) (lf 94567328825388) (lf 3020005381) (lf 3020005381)) (node (lf 6936768500368374268044) (lf 105558888153128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 1103472078054785036) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 936849886958714892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161240211) (lf 9060679766) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1144008871808516140) (lf 105015642742935) (lf 105015642742935)) (node (lf 794717) (lf 134702523695130) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 7305658340891777351716) (lf 3195173) (lf 3195173))) (node (node (lf 10537312397) (lf 94563771711512) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 105559827857472) (lf 4765294659) (lf 4765294659)) (node (lf 1603340847750594628) (lf 1130534359763107882) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 119856096296984) (lf 1409359877) (lf 1409359877)) (node (lf 100066766635142) (lf 8043735265026314502172) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 123153356210272) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 100064886964278) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 6845808680) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470487) (lf 1130525561656688652) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 7305649324896429572116) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 123154362826848) (lf 116558232961156) (lf 116558232961156)) (node (lf 21072691226) (lf 1053936878858616876) (lf 21072691226) (lf 21072691226)) (node (lf 69825498701903) (lf 1130500274499485732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 1071957877390688292) (lf 3211569) (lf 3211569))) (node (node (lf 1302679) (lf 1008911876090232856) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 105561170165824) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 1130534360165761072) (lf 61030076801099) (lf 61030076801099)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 85770967367708) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1008892085283848220) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 8191327221019652587528) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 105562176782400) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 8053882920) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332287332377) (lf 1130514567077117972) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 9060679782) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 1008906378532274230) (lf 8523341871) (lf 8523341871)) (node (lf 1008928926708908190) (lf 1103475378334548006) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506491) (lf 1071957877793341482) (lf 3506491) (lf 3506491))) (node (node (lf 105563720745104) (lf 6845808664) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768159698950) (lf 8634085149367948017748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444022773874507946) (lf 1130511271360757822) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 9060401192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532859376786292748) (lf 981879282806915112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 1103489669972656136) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 8191020978444014092300) (lf 2056429) (lf 2056429))) (node (node (lf 1712273) (lf 1053958868151468043) (lf 1712273) (lf 1712273)) (node (lf 2523172) (lf 8265006130714777223212) (lf 2523172) (lf 2523172)) (node (lf 122610379350219) (lf 1103489670912180246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 936849887629803542) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 1008892084880637976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130522264866586662) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 8781541999571487998020) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 139646433263640) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 119854821228630) (lf 14564237449) (lf 14564237449)) (node (lf 13503516619794991923246) (lf 1103500669249847366) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p37768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426463c509b9a3606c467850919b4642446a150438126067c821509184de363237cc8010df1423e33a82cf06fa0c54848804f211d426602780aca12f01f40619047a08e1b3a84ac4c502a5424e1678071062a08ea387c7df0e1d424616780710cea0df418a80f3010e423e6a1908d9b46092c63c508b842a2b72844c6770cea2a1c54585f71509421633b81fd04d540de33a838d062a0dd26eec30706fe420a112c22520d636fa112d037044a1a0c33f82d705420b2c8308ddca0ff0abc03486750186412c375837f0d7a0dd43928307046540de0e09036a0ef024c055503ba0761c82822c6790cea41148258e172082413a81cc1b1029d40de81c830720fe089414b8dbf210a32540758065051e367c15690770cea40dc1bc81df059e067c6c28ce50492414c01f87210d6a1b3c03e8ddd02be0c5c68a5087832e419a842d07f00b23eea841c2e11fae08ca840c8010e4141fe112907da0d641e283dc8030e1541e6341867f0cee0a941548097059641ca83bc2250d0619fc33b8675018a0324065837905e203cc1529075855241ce0fb826aa0e3117c2b3506f90021dda836c8030dd141ae0e08675058a41a61c88378844b08946ee50678cf2419604a8182a07b192431e806f00e20ca481e4225844a4182831c0c905f1418633a81c1071e0de282dc0f1010d41560e3902e844b19d482a80cb01a210546cf8225058a36fc1378d5d04e2330402c80a9059e361406d8307062e345402c821b006640bc0cf905aa0bf1bfc3ef8726a0b734cc08581b100d233947dd8c9502be00fc12480eb20b3053c03e86f920772004367487390061bd2112d03b1bba0e346df81c1044a19d410e8d5d048a3614439831506f940ee0e0867506f221ce11282cf058a36146df8245043a357220ac67706ef025c82c42598d861ca2112c6790cea2a2c53f8225039e40ec71042258cee2a1c43a905b1b3e095c12c83770bc61634437887110e619e453f8675151608941a6903706ea0de418380cb059e0b146c28dbf04661c9435e86eb082a030c07380eb19823254350c04f010d105682084150d42171440b87d190121f4282ec72901861b0c377504d8cf2413282dc67720b30b2c133504f9f5a3882112d04f1a6606c468a90571bb9087610e80210449415e33a831720ab0e3c1ba504f835e02dc05983770cf202540c18187032a06240cb801f00663394660804501461b7435c873f209e087c1098d5ca09f06bc05e80b30cea413c1bc837f07220b846df505383e208ca827c1af0cf219d406880df209e41462b38e20a09f19e40dc81b51a2a34cc826c117030d412e170904981861cf4823c8010dcd411633c867701de0b8439e86b50dce030c2208443207d410e02b80a8a08319e433b844f089640fe7028fdf1c1d40f633a80d501ae0df281dc54114f940e633a8375206f0e3c6ee4b1f8cb62c7a81acf930cd940ce011803704351b3640986cd100b201433e503181f2021a817c679205b02540c34f9588c6159a70ec6571f291d56231858686ef19d41a68b37166a195c34e88130d9a1fcc3aa8e1d06ee0c5c6ee4e1d8cf22c8c33b8b331c3a3f7c2098e0e9c3b345470e8e0509762c623aac675166e195c331c4cf0ce10dde3318b3486eb0ddc06d83748cc72bcc33a8b37069a198c7ca46cb8d961d52815c33f0eae1b343f9866ea01340243ab41ff83fe080432846c9894a1e6433886c90ff940a63298690a04f14842b9502582de0632811c6570d3d3ff67fe8756a0430c0480fc7f5203b20243a3501b8fea19c23ddc7bb0d8f1b1c3fb866ca0331fdc363876f0705405e16b8382a02b11ac31450138a3e15ca808c1fb00711dae366876aa01f198c34f500d8ed61d4640a8750a01717bc34847498e920e14363876ea01320543a2500786023f1e33e8fc70e9140160a6830ea00708bc18647eb8fd618c2800c7190f2f1fe43cb47078d921c1a7ffc7af0f7e1d7a3d3c8150f4d3ff640a87f29ff703f417c479d902a1e727fcc5990ca13fde38c8ff58ff21d227f9c2f705de03822ccc033006a16627f8c66909b205342654fef868e1a427f6c2cb04c53fae33685711fd31fdc3fc87ba9fcf11fc251428d83ee0a341314fe588c63efa7f1c06d1fc303ec0434fb187723ec27efc09908ba0ee42134fdd821e04e27edc139006608827ecc2e31faf1c84400873c9fab19d47e9c3450d213f4606680dd03c1000600480050002110c25d83d902a23f3e3be8fcd8fbe1bfa7e5c0d301b200e27e4c67d0f8a3f1e3fc880a83f707e40fd86509f8b03e40df81de9f87119c0704fc188b23efa759cee91d6612ec7714fbf8386157a7dec0f9037e07827ddc0f91f7301b40434fb789da19d47d68fae83d3043c09d41e383d203240f14fb581b607927d9c77710021e327d8c09908ba107a2c1c5830d213ebe64384f319213ea60e181e10af21a422b0c09907663ea22aec56101ba15727d6c1c31f5715fc22c85629f53115420f4fa78cfa0e0c40388090ed93e9632e84e30ce13e8e28c84130bca13dc33e87a71f4320544024f9f859a099a7cec66f0b423e6e3fa87c390121f0a2a1c54309fa113434d4f998a32104c27d4f978a2a13e27cac66f0d3a3e4e3f98f91902a204a7c7c65b09b619c27c6c65d0ce13e2e247849100713e261a7833c9f0f07f416482429f0b145429b848309ed) (ReplayFast.packedGroup 6 0xb7439f86a0a263113c2259130a29b19d40e5831706f9452e1258d36a27b044482a513b80da19d433b80872183033430a50ad8cea19dc860861485bb0b7439fc2d320c10b7616e81af0e7e01b4856902f226b007c8185113884e441e22a8628a15b06bc7dd90eb071e03e40ef473f85ba06bc33c86770e7e2c9c543824918d205cc632902f213700cc00f821e8e7f0b7405b80b3044a105482b906101a2037c856909b18e2092439f50ad8b8642b41249088a15b06bc33c867718c2321c0d8842718ca00d481742dd85ae0b72393d0ad0e4d41fe0a7810b020a3312393c0690dda1c9c06185fd04713ede12d80c320da1cba396c8010e591af689e9107194d1ad633c86771b2e3f7c6ca42df80d20acc06186eb0d7a1c9437386b50e7a0b7a16ec6a105ba089235cc097059619dc133826b04da07ac83f42df8cea44d482942dda27644e415986790cee19d40e09061071e032c06880df05960dd40ef83070312452c16e9079210e108c35c911301d642446388c651f6e170c5d682df1599444e84c91128d7342646948d07190e042c07586b8a29719e433a8447089a114c8688e071f5a382a16ec675071e0dd418390610596037c0688069056619e433b82dd081a3f7c2139121006a415484c80c30dd61af43929147049231c4882914983e216bc11c514780d2414c11b85af1b290b7633a838f06ea0c1c83082cb00d20acc16e8c871b2e03ac124808f018644fe8589052a21f1fc439242dd831219d41c78375060e418416580df038244e403482b30122451c843910f0b860b74889d13f04923184632810b0d710b7633c867701d642446328fb7159a0b7459346b980d219e433a80c3227e1ba412486b918ca159c3858faf02ed443e67890bd221e444a8a3c0910312070403482b32282030c37486eb0d721af439786fd0e4a451c67890bd222606548a25147812201a415981f120a6170c124825b04e231628a2ccf1199e31c48a1c15f029d450607580e718b144fe84c806901861bac35e872520a633c485e91131b2d31a6122824918d144f613b82711a7544ee03681c1071e03e40ef808721d6007c817513983960c5c88f512f8fe21b4a88fc06f02b5441633c8677190e3f7c64150cb80d2092488246a1a0ae22bc86586a10cfe19e433a8cef225e447a865c677011202340478d191ac2071c86546a181c603ac636806d0d41447e4578cef223e089489982b30cfe19e433a81c120c20e3c06580df06ea0c1c896856703ce360c25c8d7f0b0a18a289bc5c31aed44d6183837506fe0b9a899c6790cee113422891319aee3f7c6b9512f837242946c1512d80ce030c85981528d4303ac0738c6d0d42328a88fc1030216447a895c6790cea13142b38d82a25303bc061512785fe402419f5125902a1d5a891c0ff0b0a079a890c0eb01ce42448698c58a23f415468c511d81ba0df288dc6790cee446604c8422a22f0bfc88ad01f0cdd444e04886790cea426c68d80c30dd21ae4385817709e644462b38d9ca21f105407180eb01ce31c4653804f221b024c056473f882a071c8178111199e419c0c482b3210e329c02280a30dba1cfc171510b89722ff2884c18902ed441e1378ca0a20b00fc03e51038cea192431e81c120c20ca41be51019aee16bc6fc50ff90061b72824d04905c543f61839052a1f719e433b8d191a5216bc7ef8d269f4318c433e8fa10fcd1b36366869ea1f31b3481150f79bfa43c470a40a980b202a287ac8030e5d42c68588724a1e701a486a50f188c643327eccd77190e43540758fd8a1df016c05650ed8126013c05450eb8d061a040278051035943a601e86c3010208d436780170d6a1ddc1ed50d388aa434a84fc44d08a237e2362c78101861b1437846c38e421ca435a86c30d9e1dfc84f50e78d7a439637580c2a1c7030c37386eb0d6a1af4367877b213f427c04050e18fe21dea86fc28f04cd437639487b50efd436e034806b1ae543660f5826aa1af415c6ec50d583e208d2869c09321a319e433b8422a19f0e9426283dea19b19e433a8566a19740bc16590c9806609aa863c0690cee08cc82981eb1b124316165826aa18719e433b844d08a242fe6d88fdf1b5942de2e183a509e61062826c0952099002e047827101ce002a847cfdf1c0522be8479079082a42dc4578d8ca17b040c08590551a3532be6938fdf1a5122be85e8225211e42dc83c82cf0cea07041bc837d063e22bc657508d80fa00140a748af99f209c415c808f00e242340d8806701ce09c41bf82b9011e22bc85f80e1218310fc85350bf8cfe03fc31448af8cee026445785c31b9942361bf80711a4240bc833801f006606240eb80870436350c0738047211a028c17086dd0e7f200c39f50bda16e368a85dc0992173115407050b7859e4182857d0af018542d63f886fca1671bf4858c7f10dd542be37690ad9f9a053a847c2cf211e42ae0fa90a980e208f2853c0c30dde0b9617287438d861d0a852cfad0c51428e8508d310372339a850c1b1036a344284fc00907b5002e15986790cee0b84825873d0016019c03586b519e2340c3968fdf04b642762e18d06a13302340478d1aa12303bc0758c8aa11f0b3c049908500e20894341867f0cea0a840e0837906fa0dfc18a831f01e60384843908f2122363467c8da31a420ae40d8808d087e024c033904b01d6)) (q (ReplayFast.packedGroup 6 0x96c0f5823c8e8f348c33a86770e8d34be8358d2f0c6a33143cf8d2301fa461468c9163048e0aec0878d1700ba04e40c4821d044209b414b828503d6327468d909901ca00f412d80a30e66461e3da86e2a30b01943ab82c3230a449c8c3807f02c6348418c8ce6a30f1b4c3f8878f0d9e20043ec82c300e218d466286830cfe0be4313861d1a5634cc15f84470c0211c434c85691a6208f40e181f503fa07940cf82a6a24f03b48935185807a010464e8d17230303d414b82f8a24f189c695507f812603d414b80a8941341ac68e4a078fee1dba31ac635067234824c1c6750cee28244e18355224d1d1e5048355138518d63a38c651a421d5c3cf89830c6a345c1cc8d1d048a346418c8ce702c2102469746358e8e18d463249838e8e31944c186351a2d260e3cf8677042627ea425c1fd059209aa31ac6351f751d1e3ab8d2102461e7c33a8677130628244258a070e8e2024522c7f522e51d1e0328757060e1e7c3a3875905fe0cfc1a18209041a091c1af836104b6346439883190fe2339c37e907e9307057c6738319073234641248d1c8c6b048c34186810c6a19dc323806100b212cc0d68983024e04b4522498393a604bc4c1517d8ad215728bbc7b50d8145d6161823aa2bf19bc4b6c67d0fea20244034757a30245dc3ab896d17861a0c33f9175198a41340de902f210e330c0198c990612335c666839904760b24669915f199d45d633a86770eae0d744b7896d17861e7c33c917d209a06f48179087030600cc00f81d7010e45d48c2839918f2057c67c5185a30a318467a8249047e33ba8c2c6830cfe057c1848c5918ea31b411d82c918e2457e152827122bd45f63ab917522fa46140a681bf19cd46163ab917512da056c8be814d19cd460e0619047a08e01fa8c0d1810cee234433c8b710cea2e448bb875712da2f0c3cf9183198a06f481781830066076c66b8b7b073214e46698ce30492158c66680df0475460e3ab9175230225b45e1879f02be33e41cc918319ce06fc0ad51838cee234433c8b710cea2e4482681bd205e33d40c180330492076c6778b7b047614e406f85631a2146068c087570cea19dc5c888d10cf22dc45e18c65037a060c0ed8b7b0a7215746485181a2ee1d5c3cf80f912da1a0431a86770c8e45d4043805300aa12cc5c18b59042604b466451778cf245dc8bfc095022206540c2517d8cea19dc5b2835d183525b633a867712da0d74467517b98ca45e60368051206145de19a8d20a2eb19d433b89b306ba282282bc06f021e05627f4cfe90ae51d5e33b90570cea2e4419f8757102a1fcc5c791738cae19ba8b8c1c120d641548438033003e41e410d46a18d4235928b7c8090f51454e32e902aa0af0cfc3ab8761102a1dcc3f9881d1f2e19d433b8c55201e19d433b8c550cf230c42a08c189f2f1974337479f8cee1e7c553867515d60d5440dc38522d61db23cfd0570f3e348c1c78d208f3f415c3cf86790cee2b3433a8aeb111e22440de81870306007c08881db03ae265c56b80870a72145440d857302c6058462e481b8a721ee43de88090f7e1ea440d8f970c5a1a7a82bc79f028a19dc33c8acd0cea2bac44886490c7a0d341ae8a97064e0e644cb8ae90cae415c0de818303b62b5c29c851509c61eee3dd85728fef1fe43fb50578cee19d457586570d0619fc68e90570ce21fd440487470eb20bfc1a1820704de09341508a86a0af19dc4cb879f111e1a0431a8647099e13840b18ab318ca12b41e790309fbb1bbc0614a1d9a46413467e479f8cee19e4566867515d63f7467c83010f3e413482b89971a46049c1aa8a1d154e076c8a98ad68f3f19dc7ee8cf90602048c17f82070d061a0431a867f0c8e339c0de90871936265c0968ab3095e1e7c1cc8cf5055209dc543479f899e19dc33c8acd0cea2bac55383550f3e2b028a9c55d22a53f7633b867515d61d1440a8757067e0d54553874f0ee61ffc44886810c6a19e43238ae9132e195c33884cf09c2138c5598ad7095e12b40ea81db079e060c7ee8ce699f333e48b6d04d1a411e7e33084830a82132c34f879f0f7e206a3cac8090f2945ae4048759067d45a61358d8ea2cf0dfc5e1515f8cea19dc8af516580d219dc829823321b2346a8b1cd230c9218f41968bc2a2c30e34690515f96820d7457a4bc38cea19dc8af834f06ba2f0a8afc6750cee2e441aa8b4e8ed70e0c3b58756a2bb198429e869ea2b7378c2268deca2af025433b9156a2b3071c1be515784d2099c01980db205d45561268399210e1af465582731a7d454e29c8d30a09b0714826514f812a19e48a75151812a19e401e803f196233648a7c111033a0612844c0f3208521be40a881320451bd637a88030da10b76437822505ba422289dcd1b0b8634a216ec2d710de22bc16e8d69049231e416b867f080e18a2437c2dd05a6453c4378d69048a09246a18c7900a644ea7d7cfaf18c921be20a81c10c7a192433a82d306fa0b748a78329209a426485e837906fe19e433b8a8b14fe21bc30a843f08c2116c2338545209603bc70a8e0709e634aa2a2c1730a8a34c28a7c2d30cea07041be82dd207a105433b831f0c2a08f421f845b08ce00cc82a9099214619d41be831f06f20dfc67c80671b1a374415680ef214d42f615682af1ac142560338d9d1b2a42f40dc90948e7f0e9400c42dd85ae) (q (ReplayFast.packedGroup 6 0x5140d780db00ca19e433b82bd08a602a48ca8a35046a1ca43da86ef0efe030c8d880e51bc632c4279917b175a2a862e18d8e946b19e433b85af1bc23f7c6f184f3154102a615e806501d64672005c1bd1a4602340d780c901b6033c032867703a20e648ca80eb055e46946f68453209609b41338d8f001609bc65880a91a8d1b067eb82e6861705140de80db146a070c18591031a450c2e0468a3506fe2ec40a280db15360c2c124824722060e060d780c901b601948b48da71a8e0be45d191810c3a467c1368d8f196237b415a80e508a63eda185c0db028a28d454d8bb101ba033c33c86490c7a19dc8dd832d10260c2c15782b5057a46f48ca430ba2d2042c04681af01ba036c03286790cea19dc1858de501da111406186e70dd21bac40088030fe21b3c35b870b0e4a08d430a8ded0b5e37847ef8de309e605dc0c48381001202021c0c0c9019e01948d780188617204c18591690216019436082350e521ed43bf91b11bc6112c2798380a363037406786790cee3f7c2138de1073a131422783de8d83037406d86750cee18546f685af07da37821c0c08d035e019437786c10e22030c0bb80eb031246c41c080190eda0eac1d687e990121fa43184813a2d2042c04681af00ca19e433a8677237e08cc39487b50dde1c04409815302c613146f48de11fbe378c22584f301862dd4076853d1bca16145b551bf81ba036c06786790cee0abc15a82bd1b4e46f66c78ded04d645ec01b8cb10c3e109c6f2842f1bc546ee0a280db22052a6e8818dea946b2ec40a281bd0c9218f41a68309065a28d45bf81c323462a6a8c3c08d0576036c06780650cee0cec0b78d9d04d6099c8bd81eb04da32fc11980e5007a028c8c38728953719d41aa8a9aa34709241238dbb1ab62e8c8b3c33b1b392dfe0e18d30946b459c18491a3146a0d540de86790cee2dfc2628d271fbe104c6944b7f8cea2da251ad1a30cea0d540b78a3503a62dfc29b8b68976305140de80dd01b6033c33c86490c7a19dc68c910303860cb46b68d83176244c42798d77084e00dc13591b986763582898c34f23452ec60e18d832262036c0a291031ada192431e832d037a346404681af01ba033c03286790cee46e46b0826b04ce00dc13684271aee13cc5a382f31aca03ac15890a6968f19e433a8b4706ba2ec28dcc0db028a440c6b681bd067634628dbc3991ad146d60328247008201f28d9d12f0e8146c606480cf235f00ec01e80ab196145a606d80cf0cee07ac0f89168a35b367c5d18d5ca1a3037406790d0a3570adc1568da6a353037406d86750cee113430a8e20a29f00f401f8ca3229e3332898c6790cee44c28d3c2bf1b3d469606e80db211b19d433b8614a0b3019484687b50e5208cc009800720b1423603286d70e024232820c453208142c68588236a34719e433a835516e9468606183630dda1f7c3b2519f9746363c06e80cf0cf219dc30e8ded0b86108c6f1519d81861b9c400873d05cd466e13682f8a33345ec64d51978cf219dc225844f1a0e3f7c68151959b4e0c2467a51598cea0b148ac506d8032030c83686b68e671ed43995073a0d6363a69fc6771a7e362404b9072a327043c8c847678ece0d8c19d86990c3a34ca3b3c6750cee1d9c3da86ef0186114c82082c70c29463e8c78d32974707dc5d1415980de05628c8c06f039a055a8c7c33b1b3d46360fb82a4a3170b046b05189821e461603781bf02ad1e063b48780a2f7024c33b828904cd458e8b99155a03e0bfa849c059051e42160fb821aa0fb1ba406150559b123f8619d8da69993025c2454cc5940e0e225d1c677012e0a1413449a583ea424a4c1c16f13d1212e03280e5109522b60af8cd69097028c03f912f0dbd204e085814e8f531454241853709f11d6629b8c3c891319d40e382c506f1060e3ab8635030612243d4904d012a1a0c324863d0cfe06f48179087004e41f4196848b054a0b0c11e4489830618d404a81bd205e421c019854283071d642448d430c6a4134244875919d6025433c81bd03060654664815f0c6a06f48ab8d3b0cee26948aa89828eb318d43ab875904361ea682686490c7a00cc0fa905506591e7e16d83888eb3025433c801f037a061a244c635012a1e7c33a8677040e12240de902f210e00cc2a1820d168112263cf820d0c6a025410381bd210e40bc01985430cf21e7c42591730fe6205440987f510121ea43ac86570082019433b8b27115a082419f834306c20d7c12d848900f62692425c79f040e18d404a8677037a40bc8438033041a2cfc2a1c6830cfe19dc15482a7058209aa245c67710951226398872f0fe2200c35d86e90186150c244848b00311d1e40487588c6b18d4662917b0e8e34743cf824b1a2e18d4662805d049234640fa82208e8f18d4662874700da01447f0474798ca1d1c8b087470eae192431e8ba307320c9a697c3010e9e1dcc3ff917297471d1c3ab86490c7a2e8c60dc39906491d1e3ab906b0e8e2e8c324863d06720c925d1c757063234823a3c79f1a5e41ac3a3807900f6348c0328635198a458c16180fd05f209b45d181e703be15a42c2857d0312067c6958d31193a1114238808b01461e4c3b486e49747339c0db86750cee033c0e190851a62346c84c82b7230a349c2628ba306aa306a8c2c0710cf219dc7ef8d290896030c37488030e5e) (ReplayFast.packedGroup 6 0x3762012c67706761cfc6ce8029004a09aa8d3c02b01c145f633c867722fa469c2798de305a641846e651bb885e32fa39fc08d00161a0c33f86770676367404b848b059a099c8de826b1b06382c0f581f70576356c020873f1c2a116c8e0473f80ca19d433b80ed0882030c37486151006119435b873f1c05469e279833b234e434416691bd23754706070861f237f03dc15451bd812e19dc166826b006e19e42308426a37719d433b8df908ca18528d3c33b02e6186c22784f3011a19e433b917d2217019433b8d971c0e025c24582cd01da442a8bec09908c2108a885c26b1aee07dc15d90b79aa23006061824700820516375912f0101002e0de814501d60394076800b1a3a327469590d30c3e45f2005c1c10386002c6008d3b867637aa600c00b01b6037484691a7223607040df86790cee0cec67e8ded1bc6170c600910b1bd130060e0814501da34ec005833b1bca0fac6f0400b81b60374005814501da34ec84691a7038607040df8cc90cf219d46c78d9519e236746cf8d990d32300425c83eb1b3534ee0e181c1037e051407680e50016332469d91a7235e0cec85b51b19c42131468a50b78cf219dc6f58cfd1bda379465884c521a642dc5fe51af8cf219d46c78cf11b3a367c26286991801469e0e181c1028a03b4072800b1992468419d8a9aa34b32fc8698e14953737ac6f28cb109e62a6a8d0cd9d194e366427990d31b2d34ee0e0814501da03ac0058cc91a7641fc30f9054a0ff0cec6f24d3b9b12187c6cc4145837a037406d86790cee051469d8d271fbe42348be4d3b828a06f40058cc9213206bc06e80db00ca46940df81c10386468c8d080c30dd21bb440187df0e161cbc3c287b3211a34ec0bb91a720fd34ee33b867923523f7c33a91af23620cec6f58de30b86438c619801707560eb429386951a76096a8d8c33b1bd946be33c86750cee363c35a8cf11b3a367c34c84bf186546a66ca833b1bc1469e0bb810b067633f2378c6f1018546960a2800b199207040e19199067643428d1d1a3056e0ae48468deca34733246c7908d213d2d4684f8b50a343037406d86790cee42348208e03235232ba81fc6790cee40fa8ccc6790cee37846f58fdf09e6378a868c6b509e636720a2c145233142de2e18de2a0ff042c6784145828a43448d2800b199219e433b81c1208a363c6f691a119fa13146f185c309e62ff25a8cd8f057237b20a2d0d120fe46940de800b199242640d78065028a072c5a88d8f1bda0ae406186e910061e148d090b71bc5468600580dd01b6035406786790cee423a868d07f234a06f40058cc9213206bc032909f01861bac37687f10fbe1dec3d99199038606fc0058cc9037a037406780650cf219dc8c7833b21a233c46ce8d97098a109c1ce83d8a33f463c19d8cf11b3a1a64262854ca333469400580dd01b6035406786790cee45f4847d08f084d465e0af807ea30f057c0a85181898a341a8bec00b199206f48b2c183224f44ec69950e38b861062868c1af037e070c6788d9d098a1a64279854ca13f0adc8d3508f806e08f211dc307047541fe8d28451089e070c7105045838607046f54fb7a2fa11c26a1d0371bb134ee2f68fa0898f019487144bf8d32042c27985bf0b7205dc2a5854d0a42131c25f8fa0995f3f7c7054bb1898a44b25bfd09f1c0a11247074b519bd6073467e4b498dce030a54dd0d31bc528d68d582b11b1d002e0df800a945b426468d81f10a8d22de33c86770896113c65748138c3a34723b3c767057a0afc6b647679b0a0aec6f64763a11e382a1c0c6271b310c2e33c86751b1e365c34c84f3185d002e0e1800b037a06bc06d80cf00ca19dc6738cef1a2202341859197070233c4135803703ee33ac12391a51a2a0af43b1854701d603948cc8cf48ec7037406a85af07c2340a2a3d05d04690e0600580dd01b619d433b83810c2a34521c0c00b038634440de8ce701b619e433a867721a2341c27985c318661a648818cfc8617036c067867703d607c41358cf08017192431e814517620c2c005834d06120cb43b38813116e0e0407281c3061228b408583090576037406d80cf00ca19d433b833b0a8e08cc0f581ed0c2a09ac69f8d3b1b3e329c34c907f03a22d422a3c1af0cf21ca439287b50fe21c043b1815306c614f42a08b4703aa2daa1c0c3090ece204c085808d057606bc03281c3145a0e040f682330e521c943da87f10dde1c043b180c302a6151c1b14a2d9bb236ec1cc9187168d22de5d8830b00160c240a286490c7a0d3419687671026019407591a5116e070c710808d0576459c0d780dd01b6033c33c867704d6099c01b826d084e412c2268e0a916f019415d83090ece03ac8d28813011a06f40d780db019e22dc34c8453234122de33b9045231e09b41334813857606f40d780db019e2dfc8b287210e4a20043f8873d0ec60d8c34c8d330c3a347407582e68ecf0c2415d81bd035e03740328249048e204c5bf8d211a3a345c1cc8ba3224e22dc3b38d1a9027091c12483090386468c1c0c0db0cea0cec69f80a907322d1c5a8816f0a7228b40e98b48815336345d18d4280172ec40a281bd01b6070c54d91bb1a4602340058249048e370c6d383990701002e0de91bb1a462ec40a286490c7a0cb406d81c315360c2c4098dc3001602a48d28dec815306f4691808d22d2)))) (q (q (ReplayFast.packedGroup 6 0x328402091991aee328c1d2816ca33301942d782470a8d328637488030d6e1b9c40086db011a01946a88ca1074a00f40b6c16d014545ee15f808d0366019406186eb0fe21dec00586790cea365c6b0917b1f2a36528bdc00b0cf219d42d791cd1f56366286fc0250e42002c86f90e7a1e22dfa86fcd9f012e122c6c2834d0ece06cc046806501861b9c40086cf21ae36fc12480970016019433c86750cee020401e80410ace33046ae80df21bd435e37587f10e4a367c04b848b1b0a0d343b3800b00ca19dc8d682c1048e07b41358233005200cc183830902aa345285bc30920b140de22484430c36381a6adc2b1057635926a1c6750cee32fe16686148e4319e433a800b0b511bbe30d910a8b5b19e433a85a988ce159a2a2c10b04f30c2489640258cf219dc01286ef04f23f7c70185a90e420cec6f5854521ae42822a2ce210a8a0ae4228808d00ca07c42d685af197e151a390c0e501da46922d4c0250dde388433b867904f23f7c7018451013202346ce848b1b060af42d78d430b5237ac0d987209a871bbc6ce827901d646841608dba8e4302642458d830cee19e47ef8e030e42131c65fc2491b751c8604c82c1180109e6377827901d636ec07686271c290b7e160917a84f300943778e211c16113413c8deb0b5236742e182df0a8b360c6a188ae85bf00943778e210b523674046816b0cea19dc2d68dbb04922bac2a282de8b5b002c33a82c523920de22d4c00b00ca19d433b809709160b2c20a8d8304d60df41bc826d057a07ac0fb830706fe356c12382330e42200439e82e1238d09e637782791992459a13cc6ef22ce1bbc6c180251c42113404681b300ca0afc06184f109ea32fc6dd8249012e0afc33b904904da09a40f581f70a8e356c2d685a904f23e8265fc0970dd2200c35b86e710021b6c377808d00ca19dc160917b04ce09ac65f826d03d600f454dc0a3082205b60b680188ddf009487386ef067640dc07280ed23aa2a6a81bd0e7004a42dc377833b1bda0ae404c9041036a023403286790cee030c37386eb10021fc43c6877b206e22bc8cc91d723ce379281bc025208202340da90e7216e1bbc19d8ded0572019406186eb0fe21dec37388010f1a002c16191a7206e19dc33c8fdf23da475e04c806523ad45f604c86790cee45f281bcde5206e37428ebc6790cee11c429b91dca2fb475c8e546efa16e479485b91eb0dde03ac07280ed153641ac8f146efa1ce00948f58ded057219dc33c90b71fbe026482081b5011a019406186eb0fe21c9437791df22fa47bc8f3c455084545f6820808d036a37b415c806501861bac3f8877b0dce20043c691e70b5e45f28f3cd6d0d431a846b451df9bda37846b991db1b591bbe0129041011a06d487391eb1bda0ae403280c30dd61fc43bd86770cf242dc7ef91e7011a06d415c806501861bbc8ef51e78cee19e47ef800b0cea47a46f08379071a3722377c6ef23d9477e00586751ada479c1bc46ef8dde1ed43f082b923bd469e04c86790cee469a8f7c2b90016019433a8d7b1bca07c42d7837d060e08e28f6d06b1bc147ae19d90e6a34f115408091a7084d47a603280990cf219dc2a091dd87b2475e1ce8424a1cf00948ee90e7199247546c750e7804a47746f69041036a023487391d705560b2c16091991ada369c2d780eb0492131a8ebd0e723ae42da8f3c38d1ad1475e33c86770132475a6f6c2251bd9439e8ee86770cf242dc7ef8025208206d404680651b3e35846c782bd23d2468487391e6a3d342dc8f2c0990cf219dc8f251e78dfa002c33a837d060e4254678914d1b19477685b80990cf219dc8ee91e581be108a8f1d1c521a636d28f0c67f0c51477685b91a123ba470603880990cf219dc8e0823ca3430264005867701c603ac07280ed234209ac01480e108aa36d48bd8cbaa3bb009433b8679216e02648ee91d70d320094820808d036a0d343b3806501861bbc3da87e121a235848efc5af0c05477604c86790cee367c8ebc26b238300dc21250b789e6009482081b5011a383c85b91d71b2e477c6f182cf058a47048ee51df89e6474c8ebc025208202340da90b70556019427982c11b6203ac068848b1c1e0b2c6f1869923ae47641f69100a3b3030c37787b50fc2180a8e0c0eb2381474e19d8d96a16f00942798e0f216e365c15c91d7208206d4046806523a6030c07586271b61474e01284f31c1e42dc8e98d96a16f00942798e0f208206d404690b701d603946d8917b1971475e01284f31c1e41040da808d1c0e03b48eb91d91b2e0cec6f182cf058a47766bb8db123b7092416f51d98cfe0b0431451d789e6381c07680251c1e41040da808d00ca42dc6cb82b90186474e37587f10e4a474c19d8de323ab41ac45751d38572002c33a8d770676378c1be8379060e373285bc0650cee025c245826b1aee07dc15e90b69b9b019482982491b9a0e346d851d188c2446a8e7c2490d8147362208065074a0f6a8e5c06507b51b063609052a3930e346ec51c7a0d636ea877c26d21dd30060328677091609ac6c181f7057630046ad51c581d603946554145828a030a8e1c2490a8d47068358db0a37f19dc04b826b00521a0c33f8677012e099c13580e103ee46fa8bec44501da0194238853707b91cfe0818156804b05cc0ba917d004a035c169873f1bd500960128deb20c2) (ReplayFast.packedGroup 6 0x28c09381890272338286cc1b3011a019406186ed0fbe1ecc01290d91b0635ec6c28d7fa40212dc2018d7ea1b306cc046806501861bac3f8872501be034c01286790cea19dc67585af185e0cec1ae86991b3a436411c4ceb8366023403291f9018502a60548ceb087e4332675cceb1ada02a400586790cea159c012808d08c6119c22f8de11bda378c2d783a5239a481c8ffc77923fb200c3c24ceb99d6110c22384410c3a40fa675c0a9001619e433a8ceb0acd47de04b82c101c147d603291f499d706cc0548025011a0194231846708be1d9c06186e910061e146758d731aee36141d291fc99d7119c231845f23ee0cec04681b300ca030c37587f10ef6435c8bd85af1746131c8e682471aa102a6012808d00ca19e433b8ceb240a02a46f58de1036a3f7c6f1861d0ece37b406186e910061e148ff9206a40b19e433b844508821d8a054c0a919d60094005861d0ece4814907521181fa0382902c08d03660194061833b0cee19e47ef80730dda1f7c3d981b3004a002c86b92050d32152c2b7920b0d6a366c1f284291b25483e33c86751c06381434c893b06763654905c2c12415483603280c30dce20043678081000e151a905c677012e099c901c2f501c102a66758025011a019433c86750cee10fc0548deb1bc206d47ef84651bc61d9c6f680c30dd2200c3978785240e005c1d583ad2406363c2e18c3304b61a542f6842b1f4148262178cb0a40f438c6c79203885e0b7c65851ff8cee19e47ef8de307420f9c6ef40a9887e33ac012808d0016019433c8677036647fc3b380c30dd21bb440187df0e161ecc6a68fdf0152480a902ce0b1b3a0b7c8dd5203836610fc04686790cea19dc6c18d771b0a1a64619854b0ad212fc60d8cee815319dc33c8fdf0dd2200c3c280250cea02a490291f924061a646198c2f0cca16442f28ad1185230d41238f9ca40706cc21f80df01a600940469202a40b19dc33c8fdf0dda1f7c3d986e910061e148fc81b3087e037c0698025011a4804901cc011c16438c6ce52018d321532054c6e910061c2c37388010d9e06cc0668025011a002c0328009002a02040bb824706760624054839903bd353601286790cea380c6b98e050d320cec6ca8ba31a9a091c56851ff88c211948fbcdf9085e32d416f833b1b2933ae012808d00ca19e433a844319d618743b391f71bd635b46f681b50b5e030c61786e70dd620043f8878d0ef611c429e91f4a3ef33ac30e876708860094046816b0016019433c86770366030c37586ed0fe21f7c3bd87b323ea03f48fb8099084e00ac01a80e10582055c8cf51f78dd61fc43bd86e910061e141e98443004a02348fb91cb23f244042d791fda1c610bc8fdcd6105be328a8fcc33b21ad47de33c8675074a0f547058e0f0d3230ba8fac3d307b20f741ce83a520e644047074ceb8886009404680650cf219d46758deb1ada06d430e8ded0ece16bc0618c2f0dce1bac40087f10f1a1dec238853d07b9477665882df1b1d33ae22183d308d602340058065036618743b384690186477467580d901a619e433b815723e700d42124ceb811a06cc03280c30dda1f7c3d980df01a600940b58677233e46c46008ba304d6131467581eb233233ba8eec6eb0fe21dec069844300ca19e433b91dc9ba315a460dc0cd01b2192431e815b1836079a377c0650dd61fc43bd83d902db06cc04683a506761bba012c02502da374407580ed23d241ac8ea51f18c3637b28f7c0c3216605428f6c6750cee47ae16986149ba3009433c8675001637442b351e98cf219d47d68de4a3cb0c7c1be51e38cf219d47d6906b1bc941ce33c8677207b02642134fb7a07a03827d9cfb308e13746012846708b219fc314800b0cea037c0b6802508b23edc6f28379071a37427dbc43f011a05b401284671bda41cc15c806502e6030c37388010f1a19e433a8fb6a0e7009423384590cfe18a40b6802508be037c069800b23c610bc8f282df20e547960b6906b1961478e33a86771b2e378c13382f306f1472622c84631bf905b6012816d01ca03b407591d5067647228efc071058603828eac6790cea3eb46da51c98cf219d47d691c799760b7c6cc51ad9b3e0b7c66050e78cea19dc8734545836602342a251a588c6119c70250e785a218520b6c33b02d9437e22c84671c2d05b601290df02d9108e04c86790cee117c21150df8cf219d4005907082db0094005872121ce437c15f81b3004a023403280c30dce20043c6816d2343332433c86752342433600590cca34311647db8d9882db437c15f81b3004a45ec0b691a5004a06cc04691a1001619e433a8f951ae5468615f80650186002c33c86752342025c00586790cea19dc133826d1f2a1b9c400873d057e36b412482e2a34b025c15f808d0366019406186eb0fe21c94005867707a646946bb91011b62092411a823703d60c1c184826b1a0e035c0ad51a5811a0194061800b0cf219d454d8d651942468606f85669943025c37388010d9e019433b826b03ee34dc020824b01012a6e04b806501861bac3f8877b001619e433a86770b5e47342b380df08b209ac6da81eb238505b604b808d00ca030c012800b0cee0b045d182df04ce09ac13681eb02da43c46fc86e910061adc37388010db602340328d4d196a010454d416d811a019406186e910061adc37388010db6)) (q (ReplayFast.packedGroup 6 0x365c67883a5212a1314381878107b10eb623084670152023403283ad2356030c37388010f1a11c469d856f067637a46f1842907fa377a1d6c46108ce0ba466480a9011a01946c78d9d1b12365c15880c30dde12dc6cd842907fa364a174c46b015219fc31480df0152002c032867508ce0ba405e81b51aaa360c6dd837906fa09241bf830707561b046ce43ab81be034c33b826b04ce07ac136908285d3119c06f80a9011a002c032867507560df418382e91b0636ec12482af018644fc2fd42e981520ba412683ad217a0ad46b243ad85d2002c33a80df07560df4183837906fe1184054808d00ca030c37587f10ef61c941d687411b9a35da3a0c08d00ca030c37488030f0a00941d284190da7095485643ad81be01946d883a507b2368c262914d19e90ba606f800b0cea0eac1bc837f08c2034c054808d00ca19dc1d6826b04ce00cc0fb826d0bf61ddc1578d370082092c04086d30fe21d04174477781be0364054800b00ca35946d88d3f074a010412380810d9e20043bb83d9098a055c67a45fb8cee037c069800b0cea0de41bf83ad04ce09b403280c30dd61fc439290ad001619d406f837d060e034c6b28d3f048e431a1d6c0651b123584157824923390eae23380df01a602341d58deb1802459a1d5c46101be034c054808d00ca19dc1d683ab04d607dc0b68d6d1b4e351c1578249008205120b6c5f508d602a4012808d00ca19e433a8d5b2216030c1d286e70dd205b437788011006130c25b878d0f0a10642c885e508e2171c29e87cf102a1fcc3368c34875b118406680d30152023403291ab067635b46f18da7085e10a41249049196243bc6ef43ab819a02a404680651b12363c6b082b10492030c37388010d9e1cf404082e3007a00fc1368ca72086333a054c025001619e433a8677015201c466482c3075610fc1d6908d223637b4226908f0202038449e85fb1261446e820800b22ce44268788ceaa11f446c70343ad887e110c223844121ce40fa1d5c3ab075a06cc83591e31aa90eb683583ad075602a41618cc900e20094005917b211a423c884833b2315423e6f28ded0202469c84780e0a31719e433a8d9f1b1e366434c8101127a03828bdd0d70676379422b8de09c0b2d4470b84571c09435e6cc84571b292d4622d84651bf90eb683583ab01520b0c6648025011a002c03283ad0c3a2d4406186e910061e148d1918b011a01940548cc90c3a2d4486b43ad875602a4664808d00ca0eb48d08b51018645ec6f284591bd545ee37488030f0a0eac0548cc9004a02348bd916708b2117c86f84bf1c0d4686233845b1c290eb61d580a905863324012808d001601941d68b5101861ba440187852342468e6c78de51bda469c25f8de2a343023403290d781860cec37687df0f660eac05482c31992009400586790cea19dc86b8d990d3248048d38c330a96130c25e8d97216316fc2dc851f1f410eb622d8de5067636621d5c00b0cf219d41d683ab20d637262b38d54875741ac1d680a9001637241d591091bd643c46f0508f8702378a1d5c08d00ca0eb405482c31b92468c06186e910061e1466480250cf219d433b861d2162363c6f68de11fbe0eac6f14dc9875a3724847518b81524426664800b0cf219d42b39166a11f02a466490cd22ce37aa6e4c3ad01520b0c6648071004a023403286790cee37245a880c30dd2200c3c290b11b1e37b425f8de30132423a858c3ad01520b0c6648071004a05ac00586790cea03f4070893d0d32463a6e4c0a9058642341d6d06b07591a562328dc8897f0e94871442b87b200541d281531a0d0eb685883ad036635542318de0875b42c40548cc90c3a2d44012808d00ca19e433a867701861ba44018785097e363c6f08ded1fbe118c6f18deb0757170c9038c3307560eb434a842b085a3e8225fc0a9199218745a8808d00ca030c37687df0f661ba4401870b21620334012800b23f212fc19d90d99b3a118c6ca44bf999201c404686790cea19dc34c8c330a960cec2b486b5097e33c40ab81e102064422858c0a9001643640d981b1216233f286cc0a9199218745a88025011a019406190d90dd2200c3c2918b1bd637b422f8de3074a481a8c5c0a9199218745a8808d00ca030c86c833b22f733246ce86e710021e348d050d98c3a4362858d0b11b85436623583d30a6a11a405482c3238142c6038831922ea00cc0ae4d55836606d46f5416d8dd61fc43bd91cd239605b46f140a9a0d602a26a6d0b1018532be15a90529543149c7d043818cf219dc04b8aa1126102a605483810c4e37921c0c025001619e433a8381087e159c6574ceb8cf210fc33b911916fd32be21f86790cee18748208e2108a21134657920e87030e0405490cd004a19e433a867701a6037c22c845f21be47246bd8e070b5e30ac61785c306aa45ec5d58ce185e6099a1c0c0a9004a002c33c867519c218741c08d831af6361434c8101127624f4070833b23150e060d9808d00ca02a4670861d0ece030c6a68ceb067601cc00583811c2a367408091f6870301cc012800b0cf219d434c893d01fa038416083809a9b009400586790cea483c8fc85af125a30bc19d869924163672670c1b301520234032867701a6037c30e876701861b9c40086db0d9e43646a684571af60cec6cc91c7174609ac133803d1aaa0084019826d236a) (q (ReplayFast.packedGroup 6 0x19e433b8d231b1e025421545fb804a002c33c86771a4e10ac6ca448b804a002c33c86771a52365c215d0c9030d0e060128413030505b60db81bb1a22413469840a980ca024436291cc804b002c01280a901c603ac076816d070247146da80930e820b4c22d90611f6d0e06835816d815203ac0b683811fc10ba66b68ded0cf219dc6f085af185505b601280a901d6039407682e902da0e048e291d51b12024c245842b0ddd0e0605480eb01ca03b4313816c85d30ba422d861f015203ac00580ed1fc20e02174c0a901da0394075816d9b6a379419d91c68153009405482e90bf605b411288af0e4244cc124872e8bf717ec19d82e902da19e433b915b1fbe33aa0b6c61b02d9108e2b38dea82db0ba40b6800b0cf219dc2118dfd1fbe381c22590f688470ba40b68449089e381c2118e148f0b44c45a345fb85d2002c2fd90410f0a2d44228844d22121d8e33c86770ec52d4633c8675209d1e16174816d0cf219dc70b844d19d63f7c7034721a18636fa2fdc2e9075a17ec35a844b0e4236722fdc44f206e108c6ce43ad887e350a1c0cdb51b120b348df42e9815200941d682e90702089445785fb0e5f19e433a867715a22b342fb8aca8757019412483aa87030ba41d6816d001619d4169837d07020ab4397861b060e02346bd831f21ce342c5a891a1021606c45d8472f875a0e04156800b0cea0ba4385c2d306fa0c1c1bc837f0d4301948e7438185d20b4c1d6816d0c36002c33a837d060e0de41bf80650cee366404b848b082a09ac6bd826d03d60924157908285d30eb40b680a9004a023403286790cee1a841748cc9146a030c37488030e161cbc3c28c2f1866328419d8de51bda37847ef8de30702170c8718015002e05dc12d818904da09c465880f7015d32866198c2f02da1a840468065075a02a41748cc9146a030c37488030f0a009433c8677194237946f684bf1bc602648f34ca1867630ce0b682e9199236646c68c3307da3652619cc3305d233240b68d991b1e30bc350808d00ca0eb40548a3501861bb43ef87b300e200940b5800b0cf219d46508fad02b6467a650ccc90cf219d418c8567235d30ce1748cc902da36646c78c2f1b3e1a840468065075a02a451a80c30dda1f7c3d980250cf219d433b845908aa459c6cb92010d32130c25e8c332162152a617c16d05d219d433b82d119420cec6178de499430b4466486750cee3664617c45b0c291dde89b8d8485d31ddc0b686a1011a0194174876701861b9c40086cf075a30bc6f28de11ada09241f18ddf00860202617c77702da30bc6b983ed1af530be0b686a1011a0194174876701861b9c400873d075a009433c867504922b441aa82e68eef05b4350808d00ca0ba43b380c30dd61fc439283ad0eee0cec6b68ded049216bc86a477785d21d9c0b686a1075a023403286770eee35b46c78ded0492025c2d78547180307ac134826d20911dde01280a902da0ba48f086a1011a01943b380c30dda1f7c3d983ad0eee36146b08c01219a35fc6c14c0181be32823bbc02502da0ba4350808d00ca1d9c06186eb0fe21c9437388010e7a0eb433b82490eee025c82482e704da44c4134830703d608ca3bbc3d30cf219d46cf91470b5e0d7461746a1836647a46aa42e985d2186c0b6907e85d3186c1d6816d0cee35ec6cc8de50576025c166826b04ce06cc0f5826d05d10eb60b680a9004a36d41d686a10e831bbc4578d651b7e1a0c33c867f0cee16bc6158acb048e1d0412685c304aa36c459290d305491d066c482cb1a7d0eb60b680a91b6a0eb4377c3ed1b590eb605486a102da00941d68db50856116486643ad99920eb2350c0a902da186c6da43ad875a36220b6c16d0886111c22092050e4240fa34ac6790cee42fa0b6c46b015219fc0b686288bf7092435042e9811a019406186eb0fe21c940128249209608cc183913082db05b4005867505d20b4c1be85fb21ce0c5434a45fb815217ec8f6800b0cea0b4c1be8307011a019423384651ae6380c12482af036a1ae4061913f1b2917ee6d6846523d90ba60b682e91992439c23291a885d305b42fd800b0cf219d43778dc902da17ec377808d00ca19d433b82e91ada350c12482af1b1e185406880cb209209b4138826f1962351c02c80ac85d30cec0b685fb05620ba4377c025011a019433b80d301be119c2328d551ae6378415d824901861b9c37588010fe21cf4392904905ce09b48988267060e414c6ca45fb815236b42328d4320a905b623580a90cfe05b4314442b8cf219d46d38d651b7e36ec12bc6990b5e30ba0b6c2570cea19dc8f5825721ce002c33c86751b92095c054808d0016019433a867702da46ac06186e70dd620043f886cf0ef61c941d6833b1ada09248298081010a0c1c004861507b2035c0a6815b19f90eb60548fe082db02a40b683ad1ab60abc6b643ad82da095c174c6750cee32fc046806501861bac3f887250dce200439e86cf1ac2363c1248081000e08cc1a782e682db02a46d38d89237a1c840b68dba84af11ac054867f0c520ba406f800b0cea119c12b8d5523ca428212bc46108ce0ba466480df0152009400580650cf219d433b83ad06f20df41bf8307062a0c7c2fd842b055a1b0412b8bfc885702a4046806501861bac3f8877b0dfa10ac3608dd90e824602360cdbb098a33d22fdc3d31b3a) (ReplayFast.packedGroup 6 0x3374048815f01861b9c37588010fe21b3c37e90cb029e08ec6b943818856037c0698679001602b40c3803301b208f41c04727a35628d46c447218dde01946678cf10da700fc8cb438181be19dc0698679001610ac0568187006609ac0888103209a0094233816d08b61bbc21f80651ab632ec04780c30dce200436783811b6235dc6838cdf0bf7057c8654381874a10fc2158d5b004a119c0b6845b0dde019406f867701a619e400580ad030e00cc135904d0206044465d808f01861bac3f8877b0c9218f4196818307020f6489886d30d8102b6012846702da116c377843f019a037c069800b00ca34746948d2b056202440618429085e1b9c6928c9d1002016c056878d04da11c4856856908d30dfc0f3442b804a060c00580650cf219dc30e84691a4628746f68095030e454401a811119b2057c215808f0572170c6f18427087e115422f86ef1bd606e48c1442b88d210ac1608d8e88d3187400586790cee11a43908cc9058617ec88c84c28e4311a4012800b0cf219dc390872701323f7c2138d27006a061a393c7210c3a1d9c234800b0cf2192431e86750e4e41342fd832d0ace0b048268025030619d40b689650dfe1ad43b18d771a0e1a64184825505da2be237fc679012a002c0c3811102064134012818300ca024422685c31ac2333c678815f0612053c37f87df0dda030c0729087194d2596012816d0cf2025400581870222040c82680651b3e3884671808f20821bfc3ef86ed12ca030a393c0250016349c261807324151c86234800b0cf219d42b3861d0ece11a4012800b00ca19e433a867702da1c842068099084e00d41ce902f1a6634c487d84510d320f6c4b3877b0fe21bac06180e50dde434c64e47218c7a18741e9876708d200940c1800b0c9219d45bf87210e4e41342fd832d058215b40478d3b0b8644047058d070d32328269dc679012a002c0c38103209a00940b68d1523623614184912d12cb03945a34727804a002c33a8d2b1a66346469884c302021a642d780970582259407047218c3a0f4c5bf802502da1d9c23481830016019433c86490c7a03b43908095209a061c2fd832d02060444160856d0e4e023c06186eb0fe21dec37e91f519c6131484e472181da0f4c5bf80251a66346469485af015117ee33c8720898700948b244698c3a00940c1800b0cf219dc06f84c31a6e05b42fd8cc9213e11a470290d70b8635fc6fc84571c0d11a606f80d90c3a332469d904d0cf2034c00581870066040c69b843f07a645d41838469234e1bbc70a8d0b1b32131469fc08f225911a631384689a7700940c1800b1a5634cc8d3913a8bf700942618d3702da037c069861d0306002c33c86770ece17ec7028d3b209a061c0198103022209ac86b85c31a7e35fe7ef91a71bf934fe67586ef08ae37e269dcd2b08ae349a69bc0df01a600940c1800b0cf219dc22c90df08be34ac70381870b8600cc1358d988bf7187426180df004a002c33a85fb234e385c6958d7b1c2a16bc82686991a1632862628c168bf700940b6861d0ece037c0698183001619e4324863d0cee17ec8268187065a00cc081811104d633ac072856d168e170c8438cb88adb36742dd856c8bf710fc06f80d3004a060c33b8d331a3234a489d809117460b7c1358d17193a07ac07291988987037c06c80d30c3a002c33c84c30bf63284688c187006608f22fdc025098617ec0b6861d0ece34422fdc0df01a600940c1800b234a43c422f85fb0b8637e2688c0ed087e037c069800b00ca19e433b8ca1209a061c0198103022209ac675840d1fbe1ad46b98d0319ba023c184815f215d33ae21f80250306019465d808f01861bac3f886fd19c6170c6bb8d07185e337a671c0651a2a33946178d84997710fc06f80d300ca01d42458d6119e2024418480c321664512650c025030619e433b8d271a663f7c89d8d2905be10bc64e44c381be0364069861d001619e42618187006608f42e04bb19a0e337c047803f02be460a2e0c0df0cee034c33c800b030e00cc13581110206413401281830c9218f41968bb108be1704619c1b71a2a341c3bbc5c319e1170684f80ed087e00940c180650b8216ec04780c30dd61fc437e877700ca16bc68a8ce5185f0c248a145c181da10fc06f80d300ca19d40548e0f1aee122c6838cdf03e2023c2e04bb187a619dc06986790016061c01a846b084a11a25a3d08719811c9e012816d213e019433a8e211b3a360c6888ce3011e16bc0f885c18612057c3938b8c8b77367c2d78d608adb19d46cf8d6119e21a641848b8c898703b421f80250306019469982bf168e332484c8d1b227617042dd845f02da34c406186990dce1bac37688010fe21f7c3c6877b0f66475c2a592010ada130c25e8fa0968f009469982bf01da10fc0c18d190b5e2ec489d845f168d2ec6012806517460b7c68b8c9d048e43a25a3c0251a6634642d783d3057e03b4235843f00ca19d40b684691a621a644b380c30dd61fc43bd917c8e8313148c3472f85763582390c095030e009c90846ef804a002c07280ed1976421c6954381804a119c0b68461087e034c0058679070234a47058d77209a061c683810306122ec220bc0251a3641346788679012a002c0c38111199e057c01f818300ca11842338465091636742fd8417098a01fc1ec86c5a0de1b3a215c0250016))))) (q (q (q (ReplayFast.packedGroup 6 0x34746948d190702113422091f11a550e0612480251a520244056800b00ca19d406186b90dd6130c68d87f105a61c9487e837c847702b4012800b0c9218f433a82c506f20df41c6916d065102b6012800b0cf219dc0568d23012a061c01a823b084a378a11dc025015a28746918679012a002c0c3811119b2057c0818027006610ac650818301220e046b68cc91b1e1c9c2e18ded05a20e7411d81b91bd6108e23390e68477019411d80c2873b10fc873423b80ca1bac3f886fd0476053a1c0c025015a2874691800b070206e46f591e9210e48221c0c42b015a369c0128a1d1a4619e404a800b030e044466c815f1942432c36788010dce0abc04880650cea030c21f844b084502b62158025001619e433a80ad070201c4664872723a2170433b86791fbe0264012800b0cfe0e746938187006a444a1cec6770cf2026400586c1073a47cc0c3439d804a002c03286790cea347467390991a6603ac22880c30dd61fc43bd869520e60e741ec84c50ace34c2360c00b0d2a41cc01a81568d2b19fc88343818cf202b4012800b0cea0e042e0d07102d90e062158d5b0cee19e40568fdf01321034012800b07021a546938d7301d641340c382490222330a1c0c42b015a356c14786770cf2026400586490c7a19d41c0904d030e0cb401a84270b82115422f8d0b1af6385c70a83090d3213145b443819ab60a3c206802500ca34cc68e8d1921f611440758249241a1b0c0078234851f19dc33c8fdf004a002c0328461237a41cc01a83b3205e349468e8d271a32426402180eb0492020436788010dce030c221861b1a5502b60128183015a0a3c66484c3209a30cc056828f1992130c33c80950016061c088842b1942413484f80650cea0e046838cdf1b2e00fc0af808f0d82030c21f90410ace382a360c065208d0e06056828f1992130c33c80950016061c088842b1942413484f80650cea02441c080c3087e112c2269050870300940c18cc90eee019437388010d9e0e042e186d3199d0e0637388010d9e01943698ce4851f0e04056842b004a002c33c86750ece1b04826828f036e05b47ca8d02851f10ac05683810ece1b0433c80950016061c0888ca1209a0a3c6718694851f02b43b3842b07021b0404a904d194219e400581870066040c0888a9b0dfe0a3c225844d08822d4470b428fa2ae09b40488679012a002c0c381110206419c0c48ca1209a019406186e70dd620043f886db0d9e1bf43908741229e33bc66680a302be328c03e828f22951d0604887628e43019467a8cd3185e359237fc6ff219a2592360c025001634cc2618d1d1a52349c68c8091089a1b04878816c8d8309240758097004a019433b80c30dce1bac40087f10e7a1c943608ce70612300411946c1849203ac04b86770d8200cc134826d05c51b06005807302ad0e06056842b004a060c1c08cc9098641346508c33098619e404a800b030e0444826909f07a62dfc03286c10e422ec46cb47218cf2002c33a8567213e019404880c30dce200436780250306413433c80950016061c08884591a6e1c8421785c3168d1b062618679012a002c0c38111020641341e98b7f004a060c03286c10122030c37587f10dfa1ddc3a085c32362461c672474180ca333c3a08d9c8eef1ddc68a46c180ca365c6838cdf1c16023c0af84c523dd15b66d88d890b8636fa1c0c0ad085600943b383810ada05b465d85c11a6d15b621580ad0ece0e0433c80950016061c08881030066413465086751536159c056876708560e0404a904d194219e400581870066040c0888a9b07a62dfc0328ae701861bac3f886fd146a02b42158767070241345738679012a002c0c381030c9218f41968ca107a62dfc2b686c122ae1d8e136876295cf0f4c0488e0f1a0e382c88084c512351d8e124806520911b066d8919519ea1b04048912c8adb0e0404a904d194219e400581870066040c0888a9b07a62dfc03287630ada25946d8808f03e244048e14a9b8cee037c1358cea87030f4c5bf80250cf219d433f8d33098634a468c8381214a05b21c0c5af0122009468e824901d619d454d8d310d322b9a056c0ad21ce02b465d83808ddf29e41aa8a8a870310ac05686ef070202540058679030e009c01a8cdd07c235ca66ec42b015a1bbc1c08095209a002c6508679030e009c08880351ab634ec12483e11987340c6618cdc9a7710ac1f08dac8703356c012800b0cf219d46948d190ace00946a18d1b0306024468e824901d601940b68d31116e0e02377c0ad21ce02b4377904d197610ac6508679012a002c0c381111ab6423416687631b62338e6bb8d0719be0924661c30902be416265dc025001619e433a856702d93286005908723891d8e1d284490122356c33c80950016061c0888103209a019406186e70dd21bac40088030fe21b3c35b86fd0e4a17ec3b18a3599de333489591868ec719e404a800b030e0444081904d00ca07c400c803f19a6330c124830920a517ee33c80950016061c088904d1b12333c67885fb1ac11bbe05680251a52439c21580251a3a002c33c86750ace009468c8249211a0b3468d844901220ac4075818300ca05b41c0c0c30dce200439e825505c502b621580250016019433c867701a6036406f843f08b6119c23286ef02da02b482681870066040c088826b0e4e0e046d68df91a06) (ReplayFast.packedGroup 6 0x1f7c3d9838103c215a42c285491b3612dc1f78d94870343ac7dd430b8dda030a023c225008d0ba62209128844b089416fc04f00da416a112c33b04490b7635e825780a63eea023c00b067631c2012c0251a52011c12882df193a002c6328433085e34941fd8d2a808f0b5c4094025808e0094324863d037e0cb46e18399065d03ee0298fe2808f00940e186490c7a03ec196861d008e0fd40c1c00b0cf219d46368c61192a3ebc6488309030508966cc842f194d011e046802521b618745bf82251bc635b46f68de122d20e942d781bf19fa042c12b85c31b1e47745d18d47008e006435b88030ef2433c82242578c3a0ba427981c31bd50896313863d004a187406d80cf0c9219d433b82251aee383c88081bf065a341c1848b8d06760d546cb8ce11699089601281c30c9218f407d832d0c3a0cec03a82df04ae0e0420b84f3061646dc3c240fb837e009203ac2251b390096012800b05ba31f2012c0250cee025c160826b00520b7c07d842307ea002c03a8c868847040422b80e085bb009404b867705820b74135430b86120c2a20bc2df049a105c21191fb085e35ea20bc6790cee105c5b744238b5e37f42178cb4882f104c5c442579c2e10bc8d640fb804a19dc04b82c104d600a416f861d04ae03ec14742578016321c03a8257075704041cec45901c10b7607d82dc84af002c33c867518da32546418faf04ae32421c0d1bb1c290c2e685842f19350b76014828f8042021a03ac00b191610bc62c4025804a187412881b31aaa378c6c78ded21e2170c0b982e8804b002c30e8251004a01d4039833b18fa370c07d8399051e077a03ac0250c3a0944005867700ea31f46f18d6d1bc237b403680fb0b5e170c16e82e880eb1874012833b04a1009630e82510c9218f4012832d0cf219d46c78d971ac233c46cf830900ea0f4c7ca86790cea367486881838d322dd203acd9f0cf219d433b8d950b762dbc5c68b8909ea13c434b85bf0b723e82012c0250c3a094403a8182817302e47e242dd82de29bc147d0eb010d094689386348307002c19d8c7c82ab44d40aa40b9a1d640c203ac06f226a055a012c06f004a426400586790cea31c46cb8d1b1ac201a403a8d9f089a060c11d80c30172002c6388d1b00de1a046ce8225206243ac1f783f30b0e3ef211dc6790cea1bb43ef87b32222002c6388d971b3e113468d8d8f0cf219d434c84f3044a152c2a689ed09b20fcc6cd4183801631c46cb8d9f089a3584034806f004a19e433a8183018608ec05ccfad0172366211dc00b18e21a046ce822508ae0fcc2c38c1a844b367c6ca85bb0615060e6cf844d1ac201a46c786eb0dda1fc43ef877b0f66060c86c83a50b760f6a0c1c44d0d3213cc6e8854a80eb01bc30f80751b3102e60748ca7015b013c82d40759b2e002c6388429085e364c653805520b5009601282b7056a35b2012c72f1b1d002e056906b0016009412880ac801702b4012800b199202e4244908720f201d416e91710d7901d601280ad091222bc00580b9012a0b3c03890670cea0de41be81d701c2119c18f807519ea06e46dd40b9815a00940058675059e0df418f8cc900ea428c21184c2804b02b400586790cee02e404c8025209a061c01a842701be440a012c0b9013208ec03a80b3017a02b4012800b0cf219d433b8d191a3a060c68d82cb06f20df4135837f060e00dc1d58426830708ec0128d1d1a32092433b867901723f7c693840d00ea02fc05980bd015a01940c1822521f61b0c86a418380ea02cc05e80ad001619d438540b9815a002c33c8677017202540c38033218a19e405c80950016061c00f8033047602b40128183085615b4843907905ba086c35e40c18fbe1bda05cc23b00ea02cc05e80ad004a002c03286750cee346468e82490172025c20a82cb04d609b41bc837d03d6377205cc02500ea02cc05e80ad001619d4261870b1a3501d60568075017203042448251a3a222ba05cc0b90159030603a8099001619e433b80c1030e00d421380df0739030603a823b0cee19e47ef80ad004a019468c8d271a3a0924157828f044a11442d78a2d111a1ae203ac0ad00ea02e61c0906b194101d60568075001619d4167837d063e0de466480710cf21094060848b012a419c89e8189091222bc84381d720f203842e080b9055a0b74667841705b2057c4c740b9817200940c18cd31b1232ac01f815f04a2212a2e0ccf5055a33c2245c0ad004a346c1568a08884b02b403a800b0cea0b3c1bc807100ca19e4212809520ce061c89e810303ae038421f85c10186023c048848a8b8302b40058675059e0df418a830700ca1bac3f886fd0b8222b40a745c1815a002c33a82cf06fa0c540128cf8891341ac0564425815a01d40058675059e0df418a80251a4101d605686490c7a01d41c0904d194212248ac838d06510e0607580ad004a282203ac0ad00ea0aac1c0904d22050e06056800b0cea0aac1bc80251a320abc8b08d1c80eb02b400586790cee0e0404a818700664314212823b015a00940c1806500ea1704112856d08a2113489985f90d6a092412a8fd88b830e04215c0ad209a0b4c8814425870202b41ce82cb084a023c0488d96884b00940c1823b015a0e041ce82cb05a615b4112806501861b9c40086cf0bf6170c8ed8d76873b413488180ac870308ec056834d004a)) (q (ReplayFast.packedGroup 6 0x1dcc3b8471f8ee61d8238ec7730e9d1c6e3b9873a8e271dcc38e47118f7e1ef2385c7bf0f5d1c263df87988dff1efc38d43af8fca0eba37ec7e50fa91bde3f287cc8ddf1f943c546ed8fca1f1a358c8150d611bae40a87ce8dd31da43f146e78ed21eda36ec7690f251b4e3da87e08d831f7c3d946bf8fbe1e92356c8030d591af6401871e8cfb204433e46bb901e19f235cc8070cf91ade406867c8d6b202c33e46318fde18c2359c7ed0c611ac63f38630875f1dd41d740198d7e0062357c6bb00311ab635b80188d571acc00c469780d232ba34ac10b00ce40e2340c0971fd90a3604b828c883f026420f40b1812602c2210c0990841176633b85d8848701c4121423f80e208fa120c071048109ae04b826a84c7025c1314265812e0992133c09704cd18d633a86b08c3f19d435645fb8cea1aaa2fcc6750d5d12be32984ae8a1719e428545dd8cee1772286c6790a19143e33c850e8a1319e4284415d80de0572057c093015d055e0378156896b194c25a44b18ca612c2256c653095912ce32984b28bb719dc2ed45df8cee177a2ebc6770bad060604a818082ff02540bf4185812a0612288c6790a2105b60d9816c8b83002c88245bf80e23e1a2ddc00b192116e60058c868b5b002c641456d801631d22a4c00b18d9150e0058c6089eb002c63244f1801631f2261c5950071122e3a584898fca1ce2215c3450541109e0df911e82ab01bc0df8154884b013c037905a8847091417144178afe3f02055c09301e602aa1f7c1c30afa07821f0c07307c10eb60e1856686c715f4174c1c30ac90b7630386b0851f1a3c1cd4269836e41620c3c7690f11030e4008708810f00648bb8728804b021c0128095001619e40de8187004e007c8188c8718fa02440de9067032a0624843904d001619e433a8c7518c2450462c8c5d0562019c0db804504d2028c36e88030dd20ba40618c8b08963eb46484269801609b4138915718e1021e04382c300e2009404a8679037a344211ec03507a1021e33c8025012a06f40c3801f004e03f482686490c7a0cb4005823d010e31f211ec679012a06f40c3801f004e03f40b58757047a021c128c00b18f108f607e8399010e1e140058413190d056e1098f9c804b00940ad8d290016319407c8071010e013c02a8c9d086634920adc15b004a002c63e80f91bc601c4043804f00aa32c42198dde847701c407c808700420b4411e415b8676056a112c1f503070b44854415b804a3324038800b18e203e46cb8087009e015465384331b2502e60df80e0815b00dc1e84047819203342b34025808e009405c8251001609a46324025808e34a404880251a4634646ad80ad1a3a002c63286830cea19fc12b82691a2e346c150824504de1bba056cd2302da34740348d31116e002c632806d06fe095c68b8245030602b464e4075812e3e7a023c0250cf219d433f80471bc6056c852807482b701d405cc1c30b5901d66b68deb09e6369c0058c7d04ae351c12282691b4e351c34186790cfe363c150826f14fd011e02380250cfe19e433a90a5001601d4643826923a501d60ad8047004a002c112823b00ea02e4648826981f201b404b867704ae0b7404340b9889a356c0d986790c9218f433a84f30d321e1449d832d037e02e4046800b04d203cc0ef81e70312067c2b48c5d0a96041c3db81770ed21c4a134c6790cea24e41d691410196030c0f386ed0ad21f7c3d9854a80eb459c0ad86490c7a13cc19d87851ac201d40df832c847708ec20b42259ab606cc046800b0c9218f464a8dbf1b0a3884036806909e61e1412b8307065a35740df8fc503da09140c482330e521ed4388873f02ed056e02380251ab606cc046800b06fe056c6438d771b62382c036825700d241046a88245030602b465c415b804a0dfc023800b0cf219d411283ef04d231b46c1806d09e61a6449c80ad02b509a61f7823b06fe01a40ad82df00163ebc64886990cf219d4568909318d1056e226823b012e356c0d9808d0d0619fc33b83ad01ae032c06d815b04ae0aa41478268830709dc073904a82b7002c64891410d32030c37687df0eca0d8c183815b03050fbe11d837f1ab606cc046800b192a3884036825720820fbc0568cc087df3574073827707dd08ee04b800b0cee31d407c825704760b76010804f0a8609a211dc00b1f7231d2112c22500ea46e2112c0250d06011c324863d0cfe03240df81d1065a0b740c18257054243b203ac047231e1134324863d047601d419682df030501d6226823b01e6024c023802505aa01bc070833b001631c403a8457044908ee0348025082e011c6ad81b3011a002c19d8ca718e201d4073822508ae08ec0614417867636221f7cd851aba01a4122904a875b025c341867f0cee41d4133438188b218a2023c3810cee011c166867501ba18521c0c67f0d06009433b8047012e0b34133826b03ee0aa407980290042356c0d9808d075a038422d846521b60e0482d82cd0cee025c13581f704ce09b40058c6d212231a482443818016416c63a40478cee19d402380dd01b6185216ec02506761a0c33f82a50c9218f4196800b0cf231c46c48d611b3a33c4279830905ba2bc2023d1d3004a011c19d86790cea3eb46ad81b3001631c46c48d611b3a01a422584f305be002c63886790cea3eb46ce80ff011a329c07380c30dda) (q (ReplayFast.packedGroup 6 0x14bc3484c958a5e12b20a1c11102fd04f60a1801f027910f62f4843c992345bc3dc85729917123425649678e5e1f4a4b0c3490be61a421a0c34112c1257638486ba92a314e44a2c5150ae524be295848d095d246e2f18c9091fb1e543e1859f0c5e128a21ec3c90879238e24684b286830d0443487f4919b081c17f4341868245cc4b3488d8eb63fd418046c989a61b22434c74709f91e5e3d587970949212632b8670904b1fdc252862d0ce11ec624685088e330bb4901434186821ec438ac71f09fb02340478342868322344a2808d09fa0d0423e86410bf6181c4ae87151f3224ba38ac88d128a13f41a086410bf6181c3068c8b104a022424987150842143238ac4950c8217ec2fc81c70cc605fa1a0c88d128a13f44128089068221a438a86630c691c561a08869111a251427e88250112198c66185fa8cc7183c30681d8868322344a284770681172630780e0868322344a28c8b09fa172447e8525011a022c2c384cf031e0d0438c85f90fee19ac4668f8d12c10d061a685c911fa1494046808b011e063c38a912506811726446894509fa322c33a86530b9217e41a6866310d2254434888490b0e0e2c26788e31236258432d86711157281c1c248498cc621a4446894509fa17242fd860d0c1e17e46458825011211ec07081c70a4e142c65d892e8cc722344a284fd0b9217ec306860f104a02240ecc1d903a603822e4c9610cd6233448d8653111a251427e8c8b0cea212443489510d22198c45585c90c6a11dc31481c1071603f40ef48ab911a251464586750ca613f448d866b119a2584424886912a219ec65d892f0a1619ac31f85e50bda2574455860705ba17647ea81c704be0dca331c88d128a322c27e89610caa11dc3e987f70cc6161a4a8c08d011632543eb85270e26063a424c6530116023c4248cb50d2217842f98c9512a232844554cb5868e32d41a788e290931d6c3fb8f8f1091330e4b0866b119a02341a69152992b178464a44fd811a024429a8551125e246c24184fc832304bc0c84cc189a6327265dc08d012213ec241891a9917023404885130a5214bc4978c8b11f9329e1a68384911b22342f48950911b329c33a808d0116023c65d85130a42147443488fd0ca61a441a488ab06861d742448281041a223265dc08d011e32e64029125068532d6046808f068132c61798628995f0d34655c6070c3d329e2f0851f192a328e3758804992302440478c9099431f5c38d8281041e223264ec96d0ce11b1e3d486c70f55326e22c847b01c11726048808f0bea181c2e44c958122023c2f7895112ba32462c685ca8b9317244ae4c8b890213ea643c0690efe438412c90e5001e08d2641c09301e6038263ec05b20ed31e61ed86c501010e760e180ff07391d0603384c50e823f3c0a94c7580860f6c362807e98e30f441fe852b095d31b608881bd032a05fa632c17f20ca047c2844c618d9e020262ec05b2219186630c86908987165c2614c5988b2159260dc0fd183530ce619815f02ca3c3a619ceb102c63b9a617c5330d210ef633585fa87770ef41dd86509837015c3db4c01872e1a425d8c29922192e8e7dd81bf003e055a5bfc60d0bf52d2616280fd16912dd624084f696d307b48da8b51a07608ca5a4c39105f12d1e7e3830295e301bc0e580e087270e4c3484ae7860e447a54dc07f146b1b64516c6dd08e128768068382941318442fd498f83960b141c6831706e525962f789398c0e176a05cc06f017122de06d81de8c4b189434848af8b16168a456c2b921c9212e0e78372902b015c83b480f81ea016440748138382077a408c3490be60a9a1d5c2c5039e0eaa407c297221920060e78800901b0e7c1ec480b8c120382404c5230cf9201e190831d0ca1200e23183e090030b4c7e147f98bde17723f8c0c302ed1fbe17f900906791fb682f8238803305447e680188fd706940d3829d8c421a420d4c1a90d210a6e14e829b0d2106ae07b81ab20ed1f9e39486f10d9e1e0404087e580120f623f1c4c502a51f8624f81328fbf06240a040c1818200623ecc6a906e91f561d883e08f9f00a410d47cd8a4e1e123e3c6a906f91f1602c907683f707ec11147bf80a63ee23dec6a906f10cbe1c7832e8f6f067c83b47b5809e41da151c5f105410a7e151868d053d1ece02787af81e644323d2c2d306e51e663d384f68f270dfc1b9478b81ee44323c4c5f105491e1633e87838e420e121dbc1a5034e1a421dac3b7076a19423bdc1b50e511dde02c829d22191dd63a887448ee7043c0ab47718a321da635a87679fea0bfa3b2c74505fd02ae02b819f01550cae01a815686470c8c321832a8ec743741ed454780d2151a3b0c0691a9902a622480a88d430abc35046c380d61b0a3abc09121c512fe04884be8a8b0aec2a2474f80d645223a0c44b219d1cfe045884a8e7701747ed400b80163eba040c065010101f6032807c81070194041407f80ca01fa042c065010908ce034823284b7023c12d4177811a05da1edc06b07b5028e04580a287b301ac1ec43df80d60f7a1eec06b07b908e60348238846b01a411a423780d208da0a9c06702a505460338150829f019c0a744198122106216ec67505b91ce63fc87ea8e5f1fe43e246b990121ae238bc8090e2d1abe3f886ae8e5320045a446ab90021aaa393c8010fb11c9640087828e43) (ReplayFast.packedGroup 6 0x25c01780950a3605bc78d8e8d1dda09d433e871f067e0c241218f18904b36c4430883f0cba1a7628c915e84ff20c413d8deb066a1aec13f88250d3a217447a852704aa179c6b08cb906ba05bc4858ded11e1217612a85e7012600b400e80970a4a32e474b818b02763b3a34ec83104f637ac19a86bb104a1a7447a8525128221062f5882d8cfa1c7441c469d906209ec6f583350d7609fc41280990126025434e88f90bd602842938e8d02de23c46f6850d1afe242a34ec83104f637ac19a86bb04fe209404c8093012a149434e85ed01423a346c48ded0a1a25bc6cc889c8d3b20c413d8deb066a1aec13f88250a4a17bc32e80990126025c04a85db0bba17d4325850f0bda02847468607100a05bc6cb893d1f221a72412c85d107e148c33e871d11351c6e2f7893884ff37ac19a883104f61aec04c8097105a14a4420825504fe2094430427f84aa179c2898d610cfa0d3438d827e908320c413d8deb066a1aec41685290a261a2c32e8841066a024c00e802f043e02844448e929083026404b883f10ba218443584810bba16247d0482d866a218c05088f5012600c400e894107a20f2474c46bb8d76076c47a88c50cba026404b884109c2228c34585130a5a24a4240882d0132025c2ee89410b1224061e486b38d6623be38484a291470d1c450c093005a007404a889f827e06b235dc1db068e194c29986ba905b251c12a882588263d7235dc01d012e00bc4a08223042a3ca412a86910bde251a13dc8311bd609ec35d882d1049226e4338839842a0bfa416cdb11072218441685151f4a1fd435c883f8bd6219a41ccdb1012602541a38533035a048c41c8515200e14cc1a385e1205120e6703883e904b1aec04c8095104a144c28e8515107223c47d2850d0a1e1fcc477853508fa1e747f848258ad2226c26e8824913737a42f588f8904b3e343fa85ed0d711aee2b48859068e209213dc8310a4209ec35d88c9117620146d887a7118605bc3d488be8d7709ec29088310d7617ac35c87f511363e3426b88ee913b14d487c489b9062148435d85eb0d721fd433e871f1b62226c19f816f1f1a135c487489b9b620cd4418827b11360d3444e816f1b2e15a406980cf0abe0b7244ec34d1b5a20c40688093005e025412180a11bf1226e29086bb0bd620143d3865d031215a444d8db1113a24c46c487a9123922762f588050dd6034c06782550b1a358465c85c7069a05bc2fa8d970abe18d244dc5eb0cfa1c6c4028099012a240412a858d1ac232e4358834d02de11f4478850f04ff0a3c05082d704fd1aee32e85210bda1ae43fa867109ae245a13dc831066a148426e86bb0e12125c0c48093005a00740978141094a18b43388e7104f61fd235dc7fd0d763e3446448319b5a226c418889c90ab14a46f6483191360cd46d688310a6614bc70548319b62228404a8831114621540b78eed029a227a705c0cf018a0782451c093012a0d1c0ed81ad1146048c703d0211f49376680e8300913b20c4016801d012e025444e813f025a0c043a287511bb2227a702c3010e3a1ffc3384e038bd2229a6fec4e90959377e2d08ddd8dda1d2a6cec3450126025c1798d9c906b049c18048259192231441a8ddf0602209438e88bb0cfa36c428a88c2882337746d88127107d103e207841120d937e67418e8b06123a3a444c20d042a22226f6c099012a15442864deb81a2033c04c867506fa00926c4cd8910d5209628e84dd0d761ad438488249bd320e445d88f512da3e926f2c4130b89378e20984f69bc3137c24084a49bbf024c04a8123025a06b429988ba9b63026404a852b1b6137766ee8127025e20e26eec82d025a21726ecc669029a0c3c756833b1d55374633490049b9b11fc26a84a49b93104c79645cb8826172a6dfc4a51b770c046dac71d0f3536c6246850e9b5b033c016815c9b4f0d146d1c093003a025c0178d9f84420a9a6cec5f30549366e35b86ed0b3d3666468835d12dd365e49e835d118536561538d93803a00bc1104ca39946171a6c7c30f1b1b1b2c3374d8982de24c249cc099012e24e26c1c65d1b051d4e3a387529b0b1b2c1874d83861e19c4365c6cb0ffd23262f588c89aff14d41ae90f89af71dd4187495d92ba128a6bbc6070c5135ce1648d6d83fa42a26b2c2c3215509ee80e86b904f60c126b0c5e704aa2014892833c9abb080c10286509ab711241d283df23fe1062355c06903da1aaa6a8c44d074a16bc1ef4d4d8b5e0f726a3c09108961ca26a1c2bb0376439269dc0eb01da3cca69bc0571a6703d4144910c9a63071c0bf4d2b81fa34a60e080e09a4f03f4692c1c301c1348e16082851a4307dc1314d1d83820b141c883729a370e1468cc76d1a2f407417f486f90de1fca68acf9b0cdd34462c685a29a1710bc683c4291ce9340e4b68f8c99fb162c2c88b82986730cc67e815f02ca3c4c2e18ef699fb33f40b18ead0b863ad267eced10b863baa67cce7d02c639922efc41f0bbd33d607f80f31cf533c6162837299df1c4435d47e180961f82675c0970596038237ac49f0dea01fa673c1050216399a37ac6f5026533962f9910c99c738f42e18e3899c3019c8f74cdf80c2088266ec0610071336615681ef04de096a669c1c5022e0572667c1c705960dca666c29901ea4432661cff50edd32ee2c585a0996b11fc26884a49943)))) (q (q (ReplayFast.packedGroup 6 0x115482a50c7842632ea862c657218717a48af50bf825e3a2a85ec455084142ce2f48826a16319ac2fc50ad825e0c0283fd07f18754296097824f0bca3272851c53d04e920762f286b88f071e0c40e50a1890211fc5fc509f842642762c685e31f933f242d0509985a618a2833d0670ce1425633085410d99424629e8bf8a11f1f4c3978252a09f0d3c827508d86b2413a7ffcfff0685403e32d900ea10f071c1bc508582460c02841c12d060133166628670a0ff134460750798672350283ac7190c5141ce38487c8a09b1184166826b006e40f240cd04d103141c63fa8672a0cf383c3fa50658a723a3a364c47f0d9141860118220a0b718cc348505588c218a2829c2f1055140261a1900905fd21be4378670a0a314f42b946c9825e196c364504f91563e32826c7f722e5411e0de81dea08b06f40704a458d722912254c12f081e12a2821c1fd059209aa820c4d7139140fe0de81e4a077195c64e503992da19ca81ac3311ba5403e26b8c9c9c73002c71c4c7180c231c247cc68511f1002607680089a8701a46a1474183721d02054c0ed01511a8607586a0920f14744834ef780d23bda6f0c5171bc1339607b8ce49a9b11446a64d2b858a34aa3abc44d0ead12fe22484be8e9f0ae43a7473f807a1cfa6fec52f1bf93f060308fc09f5f07247d74d118bc63442464c117119132d61ac900e9763147465a45cf81ee2ec22d6c679030a00d433b906501ba40f40e380248017035403680730b5a19e406c86750016159c2dd450583921412146c2cb051906ae02b81aa84cb173c1499035221a0084011826501be108281bc5af0d8540d606580cd04ca00dc210503188ce0b340704ff79fee0c02817c215050140a60918304a04b13a42c3502383ea090a806c12d1b9940161b4889e9fe30d3444f4fed841e17ac65d4fe3858609027f0c033003e08827efc1f5047d3f6e07586c29fb3193c1944c7981ee02ba361cc790d8522260f888889f9f01740a04fc58a5e12ba282c11f0a093f0e0f682bb04651ed607887b49f830a148424fbd891a142a7dbc51b20493cbe32b8f2e877b0de41de83729f5f117c28385629f5b03f40ef81e705f2258629889609f4318fc31b86450c9607fc7cfc2c321513e6e046810b036241b27c3c4d509b2136c5f04f5d9fa6077a488c5e90b3d209e32c858b104e19ba479c91111e6135c476491189ba134c4884f3981aa031c0ca81e09e6b17a47ce4e838b163a0c33748bf8b5e22fa799c5170902128a797d0350d353a360f68e8c9e5b0c1c6674eeb8c060e347754f298492224a78dc6410c9e0cb278bc1b9098a05421c3c387140e19ca789c30706653c3e0ed882a9e13031c00d910c8f9f006c3e74ef7811e07c43564eed9bd61a42775c69306f53b9e0ed83388a870354013819902fd002e29a80d901aa01bc036802b004e19e42a19073205e1314005890c9da31fec3394ecf83da08ca75ac19720ed3ac612a8f889d5b196c3384eaba0c20092754c1f10a8d3a9e6ee85a49d2f0ad48794b69848e2da2747c86f22e53a3612288f49d1744541804e5b804e006c329813e9c53396c2198e289d13175413541f383e61ac2742c66d1d071ac43f94e3d8efa43847e690e5001a054271cc02700361a441a381389c4316342f185a09c2f47f43914e15857642da707d01d0609382e32b869a9c0f0d548114deb81b200ac6f54df984260bfa6f6d0210ce537ae2f784208e931d241804c79802e001c63c4de98bc21a426bfcd7f10f536fe367906f07b136b603c906c846346d436782310e5131d61cf8c749b3f084c46f4d998426244a6cbcddd05fd36268d982e29aff23ec11788b899df01cc037806d1cbe38ec25d8e589983035406381e692df246445e822f10fd251e11c905f02a525060f3834703c124f6390881c90b70a1417c482b90b620aa49cc55f0bf122961068213114924c62968690923b01c40368e431e8a092c78e49178492091c797490f803600a4110490b80e201bc1b48322920f04b465a48f98d12367a004c6d50efa0f64004807e91eb0abc2a346c38d8608d2464c1c502ad231652584d714b9230e0f688bf857a08d245dc13f027214cc25648b381ba03340f348a38766107a44fc66b0c3d1416282902c913b019c0dc8fdc9137141c7d84889856a08e20cec19d028521ae12d87350dd217fa431c8ab0ce5218632887ad88c217441e084208dfb1bf43d6485d90ba26040968a4290bb049c09789ce905720ac097883690b7049c096885a90b308541068886907f01c4854802f01c120c67538ea90cda10a4413c7f50f86167a412cddd0601103e3cd82838e3a0c0a129c58d0b3d093e3168dbe847b19ac1b485f882eb070467540d1803e08f204fc5eb041e0b6c141409d9b3a02260688335104a36c449b88b3104e02640498089003a025c017809512ae088c10a8f171d263ce4794817302ea027c04e824f04a6103a412c0d1066a225c48388b300620074017895707a2087c1e4820f1e691aee04c80950a5a1432208c4111d1210a47424411885e10cc784427b812600b400e80951b6214b444f427599de15ca068c3351bd620c413d86bb01a2232442c82751176149445f827f8cb6330213acdb1118605bc049809501423a32068cdad1bd60cd4418827b0d7609fc41280d10bda149c33e871d08220c02068c0d10126) (q (ReplayFast.packedGroup 6 0x155493086410c6619545b28b8f0a4e136c9318b5902523edc6e68b710f3614a4285871321e1498e33a852f0d22178426d8c9ca4c3233c46881dd24ba40062aa8b7e9f6f146c2408129094a40047db525f858e349a92ec36d06d60382661ccc3243d393e76b8e4f02be3c02829c0a520a5496e04a80990a1d496683d86d0a4af073c1bc52558a3e403a816c1bd2059494e88c8024a473182c91c8628a4a3182c2ec427d84aa09f2927d173249b1ffc925c721243d445632c9114a32b4654597524985ae0e22923c21105fd34661068d18a48b09bc1c152438a3e1da2920c5ed0d6948fe126833ca42f070490b81e6a33f0d548cf523d8a46147c5f0522d813248b291dc355067d47e60be91f8a46b037c91a523985820b1c2ec52378582098a831c0db20c548d606682f8a46718742ec523184aa4022917cbff08263062916c3b3007148ae1d99055083d48a60828150a44f0bcc1545225859609aa911c5c304b548861df841ea29f453c5ff853d184131567278f6104923d420bcc179037e04825a1cc551685487e1aa83849a3334648cf4fcb8a5a12540be8fcb226346ac2874fcb8a5a4814285842102fa3f2a477c8ef22622f6a90ec17b0a1538fe1aa8d1a9b0b195c6c28848937300fc03f4917937238fc48b8f1c97370d545cd521b8652486608d8650a42f032c064837898ab095462a51ff80e2035c8ff50c180b61e2a723c0cb218126e64dc8e46a42b17943b449b984960914721494d929a24ec29b8924933f26e44cf52138a663e2c01c8135095d483e8aa8848a36b46d44f3854113b527b64f6853713c9391e7a289171c8d482e02f813ea413044c08a8650a40f0bec19252058a5a1422901cad9045e30fa900c519212947fe03780d506f20c8a8fdc65b158947e624a850aa3330ce48cc51f58cde45cc8a151f38be20d2433b85310d21206640c8e0aa3e3029415249d98692029417882a4933f267c5cd49b99372134c4dc84e1137527164e284d309c227628f7c01b005601b403983d1081547b62498420978f47b426984e113c126e65c984db137127164e584db178d267e5d284d5138926764ce84d309c2267a4cecb0b09b626728f6cbcf09b6274a8f4cb11163a13544d351e79d4e0bfa8f2c5190d69478e10a9162a3c345e420551dd8b0e15540ec45c58b1a17128edc5190f09475e8ce866ca3ab14642918bdaa3a7155431a46638cc617ea477c48111dd47462918bdca39f14cc25751cb93de136c60151c989ae138c4ee4f978e3a1ffc7cb51c789ae138c4cf51c5842a43b62f190ec9f3314647cc517d878a45f28e1c4db13ed21be32b886e9da33b442d04d978a7a3a3a688cd971a211b1e26b86c6a383148c13f4f33a0e63cca768c6ed1da1423e84785c6a37f197474251bd8fea462a8ddc4e109a6276a8dcc385140e3e3a6f0cde10e8946de30781d701c11e663cc87c0958f14645635103842a440a8a2c21322891ce633487389923145426c8c911f091e0e3c1915ca36b14e429e89d88b8f16342e351b1842643b232fc65f0d99330e66183008e0b407438246fd8dfa1712599c5e516650eee1dd83e08d8f196c36351af88be44628d6c8730ef137863d384f89b7704b46dd8de0a32f465c28750f3825a43ca8d5c45f084146a63fd86f70b6943ae29a90eaa34f138488451a58a6a17e25eac52317a9468e32e915e8f5f1ebc0d64bd58a3e14645ea495d993a18b44ae4be397c6138c4eb51a18cba0c328cfc2db070509a67808f511c9e3d8476b8f6705760c240af80eb04d1467632b865d0cb22e328ccc1570645465e22f8564a32b269c26c8b1ca31f119c7df518b8ce22d1632e865b1689461e32d865d16bd3e6640287a71f31460e1d98420a30317942f68b3ea2f711f48bd517d88fa12b28bdd08509652dae28c8b6aa2ef081c88b5175841a0bfa59cc82716713cd62c58f34a2e340a4497516d8cae45a62f4851f1939459e6ee8cbaa27f085489f50918a7242428b2c35922b9458610a82131501456e28c851f184145667d18483181d454e07a8628a2a308541098a88a29f150429c8c06a29b4534610851b14c5453628a852114b5452e0919006a293147c28c8ba6a28f146460f5145842a29fa8a1c6590cb6305a89fc6b51fea1cbc181913f0b4545061068ad2a27f0f1409184b2a27b149c28f8a62a277147c89d4a198a4e286289dc52714b9299628f852714c944de28f8c3ca26b14ac246806100ba12ca895c5e3225532c62f98cb0a033406433751338426350268ac5e31a2a094a477c48317a11f2647787c8a26311fc5ff4a79842a084c53c512b8b1a084c2d051298bee197c34d5127879223f288dc5411805444e82a9118a223179481d510b89a63022884c12d049d441e2f486b8a20b13745bb4e0f8fea049c707510384262a2a880c58b0cb23e7287ec6670d6143ee390879ea1f336ec5d850f7a2aa3e32879cdbb201943c60b5818ca1df162c6efcddf05fd43b6876874b05fd43b62c686ed0b4143ae2fd85f50b8943a623585f50c51439e2c885f70b89438e2c68d9aa02b0b5c80a428181420a02599c5e90bda2cca86fc6410a15437626e90db825e093a86cc5230a4e147c52050d78a4e291a141c2830f95435616b82a0a1a71634868c3c91221433e22a8586849f093c70250cd825e401a865c6590cdd432632c8e8aa0ab) (ReplayFast.packedGroup 6 0x232a446c0710a7a31848ae486f83e61a6c492865702b6133c8b489128d371a6c48f4851911a0cfa34dc84d0d36053406c80d50aca056c0378b8f0fda3c0a34dc851109a07cc06c80d50aca01ec0ad80c700e201bc0368b8f11e6234c66081e10a661a6c4378e3b1dea3c0c1cc889304923be2437c07100de01b40af8e51071e0cb432788848d3725cc330807300e23b8c34d8ecc90a3056c5c78027003604fc09c85331cb6048c0ad897306021d147c8915d06aa239c4af912912d217bc71c469b86021d147c8869a8fdb0c1c19a41f39152036406a856502b601cc038806f10a2241c32b88c710921fcc7c8886f0a7a45746778f831eb63c4475988fb057613046458105036e057c0a781f30fd921be4838851118e195c45480d901aa1594437894d125e23b441d893b825a3812437c07300e201bc0368f831eb63c4472f8ee91e5e21bc645845107ba04140db815f0efa3f340a848c7918e241e0ad89071292247a483c8511152036406a8565123e056c039806f0a7a33bc7888eb302be2132428c8a9124a056c42884d912e63ab43fa87fd0f2a1c444838909125e25344a2893a9153048c454892512de25cc4928cfd8cb638124b7c15b09b22142454c027003604fc0ad896f1152247a630cc611ea522a632b8123115238124b7c96f129a33f406c80d50aca33bc0ad80c700e235fc42684d91eb6079c1cc8f291ec935fe039806f1e063de425d8f7299fb19840ad84d7024638124b7c48d01b203542b2852b1e72142a49ec93d243d252626c884c925b01cc0378f71098a3c0248cc105090e132a03dc07b1981243622881ed09f1231e463815a91f701c40378f5b06123c4243fc5d50841219645288708f7721941098852899b17841d4c51f0d7101ee03d815b099a0ea43dd47a982de1ea2414c07300da39642d78e628f77147c32a87ba899b056c26b887f12310ea60ad807b075220a4266487f8caa21fc48982131e6920a641488c789ae22a6271883a905319ac32a86410ce21fd480e88291152231c47d88330ad6215a47dc01b004e04e40a68847060220ac29584b3078a42cc42148a98cd6195445488c7907615ac42f48a98a6e220c46048298cd614d41a38829115222f429b88c0915314d432a86710fea0d1c414901d110620ec48685150caa18cc0058301025a23b464e85331bd1220e29b814d107920a63198641001614b47769204899b056c03d84cd124a2524271916d122515ae2718fb6899b056c29e853b00f50ea60ad807b0752133429e853b92b2147c2f4900e899b01ec1d48655099a19c43fa901d05fe366443f44cd82b624942b590c512250ea603d86550cd60ea445e896f1b1a0c421d4c66b0a6a056c03d865509ae14dc29d8883119624b47568d830fea1fcc80e875106220ea423f882911f50ea615d879d00de01b426681f30d620ea41ed877f04b208d417f9175048e091445482f31c69220e0ad807b09ae195444186710fe61d443ce84cd118e0c442d591be918f195426b866b0ce21fcc358858b118d220e0ad85370cd614d4039807100de11fc25e8ef3110620a46bf488380e601bc0388ef30cd623041178882905318cc3208828991716bc7974c6180de0c2478148f382b62e3c06c80d50aca247c4798903004e006c426813f09d604b4774469b8d3616bc4af494d82b6253429e853912192526428853d107520a629585090a1637ac4a4407b81b20354038806f123e318403d8ef11286159433588d3029a213203dcc6111262134037806d003600a403d8e37048e08b61108eee80f7247c414815b01b20354039806d00c605340a3814b11a6242c4af8565171e08a41168e5100f63dca630c893123e20a40ad80d901aa01cc0368063003600a4630895f12a608841098c8b045e08a411688d30cd621342b28b8f028e052c7a0807b1c81322e06c80d500e601c478f84c51e461594335833487af14cc7f7407b87aa0f5c03d8dac98c30cd40ad80d901aa01cc038806f00da19ac4af8565171e3bd471d8f0b0b5e092478a861d1df12e3e4b9853d123d252600580d5004e1a441a3817e928701cc0388f4b098a3d4a49fd01d0d621ae4289917a8d5701043558c60910b0ff4259415b910a056c4a4430d869e0c320adc93f1286162c32c85e902b523ce479890309a22522043c1ed010e3f0a004c443001117162f185c48b8f178c2e34b898baa4132129c5e304a52dc629691f891a314ac645423180d208c2467c067215d22ae0338e3c89f316bc3b188be85e3010c03f42eb85e20bac0704129825223444678b6509f217e45bf834d0e262d3c4d991b9171d13e65c7855116e215fc2aa812911a2233c27c861f069a34ac31485e10a321c4c3c28b4e8e27077492e44f996ca15445b884830aaa14d446888cf0c1e076451989b30a363e3c3fa916f02de13e2094c129169e1c4c3198b89171e22ac57a90cb0ffe1c843cf8a96915719d42f98691069228cc8648127136520c6455866e825320c41c5812890632d945c789b309b6076c51981d503ba2e2432a88d1119e42642a885550afe15f435180e105de32c43148af50bc244640578b8319fa0284418509983aa077446888cf0b9218d27dbc1271c09172630685c89b9b0b1484c479b8c1e18d2389c531146614bc5ac852916e226cc5b284d51f6d04a60ed8a331366077446888cf24ba))) (q (ReplayFast.packedGroup 6 0x445a371d16122822caa24cd06f0f410b9624c82e509c2138c0b289690dc63c2c77682df03b63a0c19c8cad080e3c8e21b8dce9e17194c5ee821315591b8e07c8f590dc525a624c82e509c2138c0b2865318ee0ce477681db17910b960b281610ca63c2c791812d156a2fa4109812b12d2075c17286e318fe319c7adc06118df02b411046e39f72095c02a8d4885cb0dfc3298be9156a084c7ac8c7718ce0e3c1cc8c7b05ca065c8498c63067631ba172cc730562194c5f48ab50426319c10e826d0312315c07380a305ca1b8a7acc2df04ae327c20384371aa525a619c8cf712d231da791c65303b63a0c19c849f18ee2ad45f4825722653c2e0968f0a9d07076c19c8dc5080231da24cc9e30ca627244ee84991d06277a362c6c50f7525b64b690ca9d4b17ac7524e838cb23a0a776c6531dda3c8c270812714793d06367807c9e73162c6cd4f3581da0bc2779c1f7113100c60188ef29e5318dc34292509be3178c8714d918d0a18dc2ec8d911ade37c46f78df70b8616bc6284f238ca62f440978a509e2b19744184f11842a27f2785c65313aa049c5234f03825a291a77cc15d1deb00cc1214ef38ca600741e84eef89c22772776c65312f604bc4e449f78d0e18e4069925b0abd27b68da89ed13ed3ba612a83429dc7084c8b14ecd869e3e241c1824d21a93ace05282a8985f194c1a48c2e864b0efc281903c83970c9419481cb2436055a752c215122523f647e901a9cc7084c4894e5f81f2078272cc46724bd39461ae865d20061b2c8b94e41807a051267eccfd04960b8271ec6530cf214ac3484e0b8a72382a71dc68b0d1e0a92465c53311951e6628b84810b1a0f2448884130f3138d602f84ac9bc7120c6f14bc1982a280c26a8bec969b2f041ae8b4c9c0b114481b4deb81ca0202333c2cd04d50c36333822f061937a692e85f89bbf084c1068af299fb010467e4dd9808201fa6dac24121520c6c0ff4dad807a028a085c10b02a1366608581769b1b35741314d8989da35fe22f88a29a07357434042e1a3660b8267ec24b00f916b62d684f499df12ec2724c8b807a01fa630c5e119392e3e0e6911e933b111c2288ea492df023c156826f209525a607c81bf03cd0146028813e92bf11741dc83e08023004400b854692b30ecc8d5460588a618124a9c06700d20c42215c5f30855253e29485510a1525361688240929304b46ec492d8a9e433c2844913a22e18ac6ef490b825e1494127490781d6362404048fb8a5e11dc81243c18c96142c28783c1235523de22f841e91e726748f448cb9f1612b2463d0550c12175a460c41d0a1122a62938a4491330184916488d855e3f6a441c5e9189521be0de809501fe42e2432c1bd02fd21860e09068828b01940a2485f82ee496403f4859837212e49144829889e20323f6c443097620323f1c097059203823ddc449074a0f62102c26704c608142eb46f5807e1bd21c5c38b0d210bf60dc87e284ff181c2ec422d8a563ef203dc15b045a20ec48f84e30ce61fd480e908503e608b448f827f067208b448f815b1076138c33987f5203a0c040f9807b045a247c13f883b01b20354038806f024e04b442f88ed0a660cd411e8369065a157c3278885125d09fe0ad883b09c619cc3fa901d00160c04093812d1982217c476890b068e194c2998691117a17840ad883b09c6147c681422d82b60bf441487ed029a2134116827f0f75215e7a883091ecd20a626b89488fdb08b417e830700de0cd4780459d9b6a2ec2116c4cf045a16723ddc2fd02b63ab43fe87111106251441e46ab8be63f5234dc34d234914ee0758080845b0bf40a683070a7608b4038806f00da0cd44498e37048e3bc2116c14d060e01bc00d8029066a08b229dc2fd03e60534267807b02b63e3c6c187fd069a1c442fc85352025121e12386aa85fb035406381e705fa035406c855f090e056c13f815b0a76056c26c8f8f19fa1fd4091812d203a24bc17f887b042623da243c4cf090e16764268ead105e1fd480e82ff0426210a243c0d501b20bf42af84eb02b6121c29dc89312a6147628f84cd842613262f48768890f14ac329815b00163e3c32d856b0fea407417f88590f760d1c34885f310c90bf60f9807b02b6009c01484870a6e13242668cc10bf608f446082fd001613ac329852b091a218428444cd82b61364496807b01aa031c266427f909a135c32d8ead1c0a1fd4091901d0f2a24bc17f88370a3a09fc7f3859d108513260ad851f02b6213480785e91085121e0f980d5018e13242438832899307cc03d80d5018e13246bf84cd83ce0e3c2fc44c983e6035406384eb0992121c46944c98ca6056c26c800b1d5a1fd43fe8711204e132442b853319820d1c2668690899303540638487847a079a0f9c48703e61a6c43784cf1d5a1fd480e888b05fe084c4a744878a7607cc34d886f099e056c75687f5203a036406a8565090e226417f821312b1121e2678ead0fe61e747c887f5203a196c039806f0a7a457479785f5057e17f444685af10523c2c2648403036e121c7c080ed0fda057c18047ed903e233a29dc1f30d3621bc3f6853a911b01cc038806f1eb23bd42d384c10d6114ee267815b1d5a1fcc7c880d901aa1594454888d0a7522a6267815b01b203542b2853b1d5a1fcc7c8807300e201bc29e915d1ee63d4c1a68c8b0646) (q (ReplayFast.packedGroup 6 0x1144772880d0efe096407c80fb1f7239a40108f9f1932325c73582bd0b5e07b411c8e7106120e6473982c50f1f07047d6476381f23ee407c84011cea3b94228806d0046014c73487631cd6102473e8407101a39ec3bc90e101de43d43c7847105ca15bc73f81c308be46ac3f185b719b239b23b1c2451a2616bc3bf82591185158e6ec8e8101f206fc64c8c970ac639bc7dd801d0ec6037c7d68ef7873239c23b1c06d23be47dc73587631cd9158e74084511dca03e42008e75073e0f64870878f08d606fc20480ef1cfa055423882e50ad215bc0f381e11cfe40141a3845f0ac63ebc27f81ac9dcb3b945d18e649dcb12ec2048e7c9dbf03b4040442384de108a754c3191ce121ae15c886a9c3f0e941d08e7707d239d2706c08f1d5137de12282491cd2388c6f7cdcb1bb3101c73d4dcb9b82095c7114dc181de0af41248e049b2b16dc2ff474f9cca33e485b44f99ae639b203bc4510b5e07c404782bd00d213e41ed87790efe438412c874f060e01dc4ce90e49a3f334c733407780ee3bdc0818158933b06bc88f4763880239d41fa84071cee26742d7839f0ec61d3c18381549a2716bc1cf845107bd0e0607085c907022dfa4bfc97912fe13744c24d018bda268a5c6c4e109c62f725a6c35517752be65a6834f17192bbe1aa8b4c938f271c577835d1611271e1aa834f15f126de4d4834f138d26a64d489b699ff3e345c34ced8a5a4872516c4830df923e66858ede85cb086477284331cf5086621b84291cf105e60bc8f2705623caa0bcc2ad056e3cc2090c2b102890146179817921aa0bcc0908051081240d2028c2f302420cc40aa8cf700a2335403682e5097612e46e38dd703860862090c2f3067204842048dd28243014466a806d02420b948c286330c7633dc19384bb097207046e38dd70433118c10c40518242014236fc4371b891af62328183006e0f8223acd951e4632b2028c65300a105e6179833902f20a2404986bd0242194c17682f30dbe45a46c5918519ee11d487886e589d6374a23ac4750c4e15a40af80410d0e373c07686e50b0e2a6c693844300e6371a23ac56902be010421f84751536373a372c0650afa375c22286e50d9e3762372cdd70372041404786f90e5248a478b82b7056a0ae44a18dc71b82376c2328d2a8dbf067c67642f58ca613aa0bcc2f31a0205e417a82f304da1cfc0c48653067204f4372916882f305e407685f30d121af402082f505e609b419c8d0111f2028c36f912f0102091c8718d6691f30ce4329818903be04f48b4815f037e33da0bcc2f3067205e2372c18b208e347a35ec6bd05e6340467f86bd0dca0a1447c82f3145a10dc6ca4cff8d7a1b9414288f90ca621f435e82f319fe340619c8cac99ff1af4372828511f20bcc67f8d011a2610cc6cac3391b89344e19c8dca9a0342f419c8dce99ff0a1431b85f3246533b602b8140945b194c43ec06107a11ede183874e8dcb0bcc83c46bd85e60a5c83c40ad8ca6008405642198d120bd42f9871923ee024c6ca412185e60ce40908f0b003e0bd410c80e50f6e32b210cc027005a086438c81211e163f846a0804105ea0bcc136843f0ca604f460d81e7031232b42b484750146373c51686e484333c2c7f08d41008204840878cf7004e00b401986330c76194c176826d01ba04f40c48d2b033e0c9c6e08cad048603940518d670dbe091c184910f1f8505e63138dce8243009c01680330c6618ec31c82f505da0bcc19c916910fa1af40908cf7043203840bc81c7064e37041218f590612359a10cc6bd10fa3c2c17983391fc235048b08dd30c4e373c07682188d7b045c0df8027005a0bcc19c8d1f22c2374c34386330d120bd417686bd03cd21f678582f3067245a48b08dd3004e00b434386330d120bd4176815f19ee045c05c81bf1a3e22cc35ec1df0afa198c0d682891b160de419d8dc084333c2c020843f020600d400f80330ca60bb416b826d07e201fc36786d10df242041e8861d215208646898d0119da16bc67f4219843235c46b78f170852360422f8d7484331af402080650ca6091c0f682191bee37bc1e483c710fa1ab26fbcf17117e37dc70f842908be38328b4c33919a9458678582f505e6189c2678103006a007c34391610b0e070c8b44a9b81da2a6a8b4c6530672077c6e78cd5031203b40b286f507a237128b0c63b0c72079c0bc81e2a1e33a0c1724f0b803e0bd417990f09d073a0c78584d3187645061098ad89d07194c26884d71d0544ce23283e0a2530cc463b50f19f724352871cd731aca0a9a86ac33918ed23e601b802311f1433e0768dd905e23522455cce1115642e600a83d893530d544d4479789021e5c27b50af823a05fa84cca79154941a627f8d7ea09b043c09f4f998bca3e627fecf8d1ffa3e2281bc4e1049d404e09390069fcf14c47bc49298a32147c49448118126025c4084fdb89d23f12478c5230a3223c237ec4130bca1bf427b4d7b8cd205346bd4e338a52143a671cce31c653f5604c80970ff139261ac8e489f7b179429386b89f17178c8d84f83904a094a7c0c67b1cc53de633a869081eb0a9c07a90769eb3194c4d5812f12ed33fe7ac8d0119fe03b463a4f738a0e3efa7b8c5e912253d9e07680eb1b653d968d982e69eb334243138cf29ddb07b417f4e8397d2084c55a496994da084c51047a18cba) (ReplayFast.packedGroup 6 0x38343c081b51f5e39fc1d290f188be39e277ac74f1cf6055492d8e229b2b152c7398d951ce20c5c4ce4d95887e3aa47358069022e399c04688611fba1bc436981870d823a0477a845d1cee16bc6ca803304d53ebe21f83da9deb045c733808d10c210fc7548e6b00d21bc40c386c1006609ac1d0ce791d0210fc046886100d21bc40c38fdd0da616dc1d084f31cfe118c73b85af0bfd0e8621f8419074a0e8473b83e71ce91b0621f803308ca119c2308e771cfe39e427983a521e1152e7548e6b00d2045c733808d10c200cc0d9854b0c0a3bd421f846508ce11843788e771cfe39e40c384f3074a0cec36084189deb152c08b8e670066498c73c8faf1de9498e01a854b24c644cc73b8605022e399c046886103663aa473580690232046c0168027035e03843ee86f1030e00cc1d28ef5035e326464b85b7083213b493286510ba646e2932c6a30acd498e2a58605022e399c046886103663aa47358069006a00b401381af01c21f743788187006639fc9318e7909e60cec736826b100716dc20c83a51005498e73384211f5f17548dc47dd8fba39fc2278803a26639da3eec1af226639dc2218e7b0fba112473c47dd88f646ac30385648f0f33d40704605804e00b40d780e30e9e038422d8e7a8a97045c73381b31d5239ac4308103004e00b401981af1d02200c071874f01c239ec22b845908aa39dc73f8e790b5e1a64279854b0fba1e1c30284bf0d8316dc1358e6c8a971d3c73d84591cfe115473c84f3016a1c3c36081770a9606242b48fd090073a0408b8e67011a21840d98ea91cd601a42268fdd0da609644018e7f1f5e497e2d78e7712be0fb473c83e71a0e39ea7d7c6991d5239ac4308033035e18142db826b1cda2b9c4444803889a00d44018e77171e3aa473585af00d2045c733808d10c206cc7ee8259060e222411c87611cda07b46fb8e691a4639ba226c451089a3eba77ac26b23713aa67548ef4a1e343c420c5223835e447a430c8610556486e01990a890c339ac1578e6f005a218415d8e73004e34aa430ce6b055e39bc15d8e730556218415e8e81056a39b415580330c2209aa793c1b9036a3c9a90cc45d07c148360ab8e64a3f3257c73c83e71a153c8e2e18e6c8c070dec349860290a3111c15f90e48f6f39cc2b1c1b71cca06cc791453b835e055a263c2490a750f761ee81bb1ce6214416281af1932325c7d643dd8e9e114403582b9011e0c2c39486f11f9a1b3c3c083dd0b5e39ac6b28fe31cd20c1c02080810ac6399426290b905f90f7604782b908a201ac3a78fdd04b21bc43c081af098e0f7473285631cd61edc88f51f79ae642a473681eb23d30ae49114f2b9ae639aa673c08f04de41220e2c259111106be92f8e7b035e486c82341afa4be39ec3a781c523d239ac0d78155037e06f40e08e231cca399c6738e73011a0aec184920d119e09248fb8f2b1cdd1d3e0769232838b486c73b81c507ea388a0e2c1c523d239ac15d9262838b486c73b80dd243207143ea8e74838b47e48f48e6b00d206bc02182f10e9e1b3c11786f90e5202340068e67029e07147325219a432486e90d925f1cf6110c8f48e6b02aa06f40e181c11c46399c73f8e7301da13142a24fc386123f0a92fd25f080e388a92fd25f24c70704739525fa436497c8fb92618c363a0292fd1e91cd6497c124921ca4bf47a473581af1c2a496e075921c8e9f47e48f48e6b00d206bc84b808d1cce07140e3874ea4b33574135474f8e9e39ca928c0eb24670554711522d867639ca90ec6271cdd486e0df8e64a3ef47dc8fcc1bf19f147de8fc81bf037a070c0e08e651cce39fc73991e91cd647dc2a284c524330fc473b51f988a647e473f81cd19f147e622884471cee0fac73d51f781d603b48da8e6e87bb13141ee51e9838239cc0de8e671ae646e619d8e6ca36b189c73d51b18b7e023c73645df81da0512192c5030bbe0c92772cfb91c451d8e07e8e6e8ac70b0c6b2824119ba39a20aac3f51cee158c74091b50ac63a040aa84430477186c73d4155880239d411d8e6b0ac63a046b68ee5101a1d8c3bf8e6504b2055418391b103da08cc12291b58c3a39ba8d8c2571cd1004e0db80670612251c872912d221e004c11c4947801a003c4a34fd781de0aac16782cb1cd639b46e58df71cd23a5c7eb8422863f399418f8e72a34b0ab413782e299fb046490c47d9871a1f623c9c2ad04de1e4c67e5169898a1fb28b0c3ed1cf543c62db826a856f023c15b90e4a16f33d4221904788823ebe73b8f8d92be39e266ec2471ce20c6473543b5876a33727acc1b71ce20c647324f31822e055a795c61d1d013c9e7328f239192399a6b6c2ab055a0abc7368d6d1cd53be62308e790802342a090c06b1cde03bc125804101021b3c84081211cd60abc0f68dc104663a04183846708c239fc73c8d471a3f06e40da8d1f1cc9048673780ef0496010404086d70e861b3c837843f1e163a0423384611cfe39e404887bb098a399477c88c9063e399c73981b302413c2e737824b01de0acc6b982e304de39b26ecc0f919ea388c12588c380823b7a428c38d1ce11fb60ae8e648ec708ec73582af00d610242008e7d1cea0e7c12b8fbb1cd200ec20381ed048a39ec22180ef0fda3e6c3bf825904660c24428423b8ac608ec74045638bea158c73288c30ec639ba461c4011cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c08f82b709f1047e1f98e67023e326464b92511cde0b0c6da454b87be39ac1838033047d0f7e1908e6507be0c243028e7287bf0f7c73783ab1cee152c74085af0a9a0c8473281b9098a21840818741128e44b2302c3df1cde0c1c738838d066d15361d58e770642399408182c1058a39b473983090e460bf22a5c3df1cde0c8473281b9075639dc2628861020606bc1638605089a44b41838756889b00cc04780911cda3a2473c43df87be48ca008c5af1bee00421efd251064239940dc83ab1cee13144308033049200442d78e8107be023c0488e6d1cf20b3474443df8642399443081b91ce20eac73b84c5020644b41838309065e39ca008cc8700220f7a1f9c3f3089915162048e2287e70fcc7408027005a06bc163860524220fcc74083211cca06c404683ab1cee019c430843f08c2119c3788e791cfe1e042a2444d87e63a041908e65036202341d58e7700ce218473792510a961bc43c0844d08c2119c73c8e7f0a8b0e9426283d8889b39bc92883211cca06c4430808d00ce152c37886e7154239ac2a283091ce60c1c22683f31d0206bc3e38e7f06fa0eac73b83211cca13140d880350d26153427684f3083e39e22a5c3211cca2a847358545061239cc183844d07e63a041d58e77035e113c3e38e7e8a8b11341d58e77004e00b40d7854b1cde1514739925107e63a041908e65036202341d58e7710c2040c89684c5097639fc73e85bd88ce1aa41b14545889a49441f98e81154239ac1908e65036202341d58e7700ce218401981af0b7a41f42a2833b23fa131425d8e6d1cfe39f4360826b0b6e175473c83a5083213b42be855e8b7b0eac73b8027005a06bc2a5c43f08861e1a226c3f30b7a3a021f9caa11cd60c8473281b1011a0eac73b88610b5e114445f854b1cde49442268d071c460c241f98e728a97152c45fc3ab1cee2a8473585af064239940d78ae7117e49443a08e6f0eaf0c2473987571ce122fe1d58e7708a22a8473585af064239940d8808d00ce21847ee86f104b21e046838d471cde37dc22688bf1c46005c00383df029a425a6a3c3211cca2a847358d071ce20c2473983ab1cee11440d88861011a019c7ee86d315ce16bc0d78eea9a0f0eac73b8451064239940d88861011a019c37887811fba09645508e6b0b5e08e2573c3ab1cee11445508e6b0b5e0c8473281b1011a019c43083070e820f6e7ee86f104b21e0411cc239002e0f6a3a0c3ab1cee0c847328103004e00b40d780e30e9e038473d845908aa39fc3a08e789543486c16482cf245a39b244dc4571cf51d5e1c6837287e70b141658e6f1cda49441248e0c82030c847328027005a06bc08043ab806a0fcc1f041018756040473991df061239aa39ec429113639e21f9c3211cca2184081843f08c6117422b8e7f1cf239ec0dc80910e9e0fcc3ab8ce087e7115c73d874f06423994033843f08c639fc0dc886108ba39e404887290d9e1cf40a684b91cfa0f941f98e7505e2388a39ec3211cca2184081873d087e118c22e84571cfe39e473d81b901221d3c89684b91cfa0f946834803900602024c7c249098e200e00382328fbb0b3c90d475782aa388c1f88cf88e7b00d41f04723a0be22222e9d12d060e08fa1d0c2491dc90c8619083a11d02045c73385bd85a639cc16691b88743045c7338321074239bc2a5c2c51ce60b048dc43a1874239ac738831924450e861d082491bee388c1fa8e76889b49442d78e8d1bde39a21d0c44d074112f61f68e76874349441d081171cce0234430832101be00d40d783e11cee16bc573876087430c8406f80cb022e399c4308035004e00b405981b5036639fc739880102aa34ac1678e811c4639bc735824907c2381473b4321806a0e8419083e11ced0c861908e810b7a00b401381af074203847548e6b10c2038c225c1551c0a388a190c5bd005a009c0d783a101c2038c2a58e731d5239ac03481171cce023408d811910c200d464c8c97089612f439e8e7906421f7432885d306fa39b418386970e46443c8fe90e502e6200a190c1af0a960c84739473d8ba20c8432844bd88960e842a591eb1ce5112e2de802d004e06bc1d080e101c6152c7398ea91cd601a408b8e67011a046c08c8861006a00cc64c8c970d4a1aa43288e7f036a12f473c844b1a8e13cc7ee86f10e7a09640c3880304d639b434b830706e60dfc7f982e71cdd16f601680270742152c7398ea91cd616f473b83f51c4609246958e6e8b7b152c7398ea91cd61d5c2de8e808eaf3aa4735861d1cde092491944bd8ba21082190c6a506420df21d0c54b1ce63aa47358069022e399c0468861020610fc77a8d951cda0e843ab8e770b7a3a0423384611cfe39e40da84f3074a0c2c87286f10e1e43840c381771f5e1eec20c85ab0b6212f22decdf70b791d5e1d08ea91cd63bd46ca8e6d087e152c7398069022e399c046886108c611742328e7f1cf23a040da84f30de2061c3ab8e1f1c4609242dece71131e39ba1d0cea91cd63bd46ca8e6d022e399c08d85bd1cee118c22e84651cfe144473c8e81036a13cc2e183a1159916f67548e6b1dea365473681f1087e01a408b8e67011a2184081925b1d02119c2308e7f1cf206d427983a50616439437885470e1e43840c385ab0b6205dc3dd8419097b12f42de8aa0a4b707c421f81171cce218445f85af0e56) (ReplayFast.packedGroup 6 0x1de0aa8e23057a08dc1238e69043239b41ee8e7f08861d3c0b881af20d239d41cf8c7500ee33e42bb81e684330b0442d41ff9cee05c40ff868b0d1e08a430e86271d0239ec10c90e31cd50866136843f02aa388c15e8237048e39a41428e6d07ba07c410c423782aa388c3a78e0484533bdc91a41ff9cee326464b8229246a188c0ff42298c4609b40b8843f02aa388c64c8c970c3a189c7408e7b0d220a1c14a8e6d1cd207bc1ee821990d639fc2e190f083ff0e4c73841fd946a3b7a0b8c61d1d0205c492f8e6a830f0f9c73a895f043239ea0b8d1b51ae639b40d7861d1d020ae404782c3107e07f473b81551c4635947348041215207ac21f8fa100ca004c3a783dd1cfe117c31187f91cf20e942e181ff246a09b487191f706921cc439a90f502fe1abc0c3907d1cce05c425f41ff82aa388c6b28e6900820b0c85481eb1fc6019464c8c9705e607fc66e8e651ce23e6c6da85051ccd07fe8458a8683fb47e444d41c583fe42a20bed1911cfd048673b8e6b02fa39a40908e811b8248ca0bec2af00d61d3c21f8013035e372c740846108ce39e473f8091074a3c9c7ee872921ca096436790e107b245a425b8307045239f2090c2d701be06bc77c81211c45057674084671cfe01ac3a7843f03ea07f47348e6d055a339c0a9cd1f037206ec18f411f8e9e0b3c16482d11ce639b474081b7011e214208ec249055e494400981af225e443c042898f19f20c1c0ae410188a20acc92881011cda023c08e8e6b1bee381208ece7d134a3f7c73983191cca33e425d81b7115504061599251020235cc6fb8e6a82033814795407985a220fa016c53b002700d41d58e7707e6399c009843f089e11240be8e7e8027054c08080131d02113408e8e7f023e01e42a68e6b075639dc1908e6500ce2184013802d02aa39647118e6f0fce07143bf878104b21b644c78149010907161d58e7700263a0408e8e7f00f2119c1f98e67006a1eec0bec2fd1cf1054e0098e810a9a39ac08e8e7f004e00b40aa8e591c460924737401382fa040408e8e7f004e054c7378079064239942a68e6b023e21841d58e770b5e004c739802d02aa349c1c88e2308be48d46a682471cf21dfc73486d3050a3c8c2ff417d8202047473f83ab1cee1534735811f10c2112a0a9c3ab1cee1534735811d1cfe0404013802d02aa0e747118dc11cf5040603c854d1cd60eac73b83211cca21840be8101046e3a042d780131ce60b141658e6f1cda37dc7eb8e971cf61cac3c08d511a2639e42b08e748203037c03c854d1cd6047473f83ab1cee0c84732810301661d3c9288e7b1cde040416382c102a63a0473687010b5e071211bc0790a9a39ac1908e6510c2040c16982cd1ce639b40db83091a7d05f603c854d1cd6047473f83f31cce0c8473288610206141c73c809102fa08dc74082d31ce606dc13c423782fa0fcc733811d1cfe141c73c84ed00f2153473583ab1cee0c8473288610b5e004c6ad8e730b860b2c736417d81be01e408e8e7f0642399408180b30e9e494473d8e6f02020b1c16081531d0239b437d91fd0ba501e62a68e6b023a39fc1d58e77064239940d784bb1cfa01e43a79251023e39ec73780df0af6040416382c10abe3a0473685af1112385c2e94079875639dc1908e65097639f42a68e6b023a39fc1f98e67004e00b403c81b71ce605542be85bd1c463a040be839d1cf637047378d27072222ca0bec57d0196037c1b18fbf06d605f481f40798a9a39ac1d58e7700f239cc11b82c505960b4c7378e6d1d02023c0f885af1bee23d211bc237089a0e847404237864239942a68e6b046e39c40a6830700f239cc1d58e77097639f408e8e7f00ce21840d790e50de244bc37483db0c0a151473787d9071a180c740454584921512302c54d1cd60fcc73383211cca019c43080331c1a151c73681ed0d02333c7348d2304da0dfc8258e6e87b708bc11cc085246508de03c8e73075639dc1908e65097639f408e8e7f07b616f47404079875639dc1908e65097639f42a68e6b00ce21840818309046e0f6c740844d21ca41f4467912f221e08e41ea80790453200c2a240798a9a39ac1908e6500ce040c11486ad00f2151211cc3211cca218403390e5221e43842a68e6b075608e473b43db8a9a39ac1d58e770642399403388610b5e0f6c1d0c3ab1cee15341d08e6a846f153473583ab1cee08dc0478e6d059a3a041d0c5af068108de3028e6f0196153473583211cca019c430801f21ca443c11b8e81059a39b41d08696846f0eac73b88610b5e37dc11b46058a9a39ac1d58e77064239940338861058e0b047408e6d0b5e023c82e88888ba70fcc73383ab1cee13b428384bf1cf1153690d82c91cda023c43082c31cde49441908e6500ce0b3c73981b70de2061c1688e8101be047473f83f31cce0eac73b854d097639f42be854b1f7e39e427684be8a9b486c1618e6f24a20c8473282cf1ce606dc1648e6d011e218408180330ba5152e22f8f7287bf117c17ec507083d047e013802d035e038c3a780e108b239ea08ec3df1cd61f741ef8e6b006604749288f9f1cdd0476739811f075639dc08183211cca152c17e90b507be39ac0dc84c507e6399c08e806710c200cc89682b71cda0b2422682431d020c9c3358699124d047e1d58e7702060c84732854b05fa42d41ef8e6b0372)) (q (ReplayFast.packedGroup 6 0x1f9476f4007801a004467a80b70d9e001c0018e71071e3c4c119400782aa388c0038ede816f000c0aa8e23005a39940428e71071e003400880e300ca004c64c8c972102003c3948121036208cc34b8e6703d639b46988681051a066c1488690801f023c046800f1cda399c7968232810b003400880e3000a39bc042837f1eca003405b4085800a39bc0068003005a399400880cb02aa388c0d78077010a06e473f8cf5017e39dc6e087bd1d0102fe008802d1cca33d40dc8e7f0362399c06687d50e7a39d205bc01101c608e2042c00d0022038c0aa8e2300ca1ca4367808480ef00b4732801101c60554711808f011a02dc7368e671e5a4162006c01102aa388c1248762800700443b1801101c605547118065005a399473981b7001a439488787290d9e000c7358309131d000e001802d1cca39cc0db81551c46019400880e3001a1ca436780cb204601dc734400d800639cc0168e650022032c0638013011e02440078e6d1cf2003473481f7113239d408e80bf0d9e420408f90231cd5047e1848232823b004406581551c4609241218e6a817f00440aa8e23029233d2006c003005a399473981551c46092c0068e6b061221da006d1b1000739cc001800d1cd502a62be854a80ef3764008400d801a023c27c400d805a39940db801101c6032c0aa8e2300ca1ca43678077000a00347378e7502ba052203bccf5002100360168e65036e055471180650022038c39486cf018e03140098c99192e00147378e7106260c6c0068dd91cd100360fa83b4800b03f40084003860e00b47328e73036e004407181551c4601940018e1516d209247348e6f001a1ca446786cf000a01fa006c011005a399407181551c46023c0068e6d029e3f047e68e750daa0bc2001c307005a399473981b70022038c0aa8e2319f233d407e8e6f049201dc73a83e51cee047c001800f16a2131a03bc04302920514367800f210208ca01dc4d709ba2e4a008c0111cee02a401d84631e4e39fa01dc0a9002239dc039803b1cd601dc0aa8e23035e00b473281b7037239cc73f8ceb1cda02fc0908cf90d4215f423440bf802239dc0aa8e2300ee00ec7358249015200b473281b71ce606bc0398ceb1cda0abc92880bf0dae1d0c171842304da39a481983e0817f05547118077007639ac1249251010902a605480111cee01dc01d8e6b055e0554711824924a202fc73a8043028a02447c640bf815201dc01d8e6b055e0554711925100ca02fc87280111cee024473c845d0fa902fe0aa8e2300ee00ec7358249017e39ec89781491cea004473b83e5023905260218ede815302a473d80bf802212f2054d0470023004c0d780a9017e0042090c307002606bc0a487ec8203004c0d7814b241902a601d8e6b015239ec08081551c4601dc12482af24a21b0a008c157002104062d792608023399403b803b1cd60abc0aa8e230492494403281011d0216bc22880110682151c3b08729000e05347a04101847602a61e98077007639ac15781551c46092492881af1b8204842218e81015239b404b82cd01c201bc73281011042047e032872921ca05143f386cf221e001c042814d046504060db811f1ce502a601d8e6b02aa388c03b82491b823a041e98121002602a473982d30202047c7328af1012a399c0da817c823f0b4c00981af1932325c0d881b91cce39fc04a80e10c2e150c348819b0a020602080c03b1cd607c4047844302aa388c03b82af049249440328013035e1ca487287e70d9e443c0428233029a4832054c03b1cd607c4047844302aa388c03b82af049249440328013035e158c872910f04660c24906403b81520b447408077020239ec1648e6d011e0b3c73982ab24a2055471181731cd2047c223925102aa388c7ef815303ea00ec110411f80ee040473d91f91cee05c473a81551c4601dc738925101520b4474082c91cda0b3c0b98e69020239ec22380df00ca0f4c1cf840b1fbe0c6418d8e65023e43841ec84c51cfe187c1b1410181520b2473682d11d0201dc92881551c4605cc7348e7107da100c0808e7682e7010412580810dae1d0c8d2417182aa388c1258e6903ea337a0a9cf59028902a6038807702aa388c0d780a91cf642ec73c81711cee054c0aec24b02b905c6054916082a702a473d8071035e10340a98e7f08b21f8c0708e6d0c363a042e1861b0c42176c4484153889202440548e7b00ee49440aa8e230c363a041598153028a01040aed0ab1cd102a68fc8e7700ee0b5c0aa8e23035e42ac734804104963b7c36b87431e1642a40ae883e80ef39bc03b921d030d01de31381ff1cee055471181af1cf601dc73c80a91cda025c8ef8e6b0c3a3a0468582bd046e3f041238e68815339dc0b881551c4639ec03b8e79239a1dfc12c822902e639ac15a8889043202a4183899d1cc905ce73b817102aa388c73d80771cf247343bc91fd03fe06bc03c91df1d02025415c84bf1cce05cc054422980ee39e473b8e7b03fe06bc1148e6b058620fa114c17102aa388c8e6877921ea07c415a80a90c3a3a043db91e9058a466a10cc44302aa388c3a780651ce20e3473987b706120adc887888880ef07fc0d7809923be39ac73d8e7702aa388c30e8e81057a08dc1238e6900ee0bcc3e78ff280ef0554711861d1d0239ec15e8237048e39a43118c99192e01dc34882950439) (q (ReplayFast.packedGroup 6 0x235c183837b11b6215c78048db81ae035446b830706f6056c26d806f00da2494724835902c63bea46bc0d5018e01bc03681e709d20404091815b23fe330c46b48d980e201bc0368027003604fc48481010cae133c338908d0ffe22e43908ca70645233e255920a918f231c79b487980e201b448b415b91c20ce4039807102b6243c43c8f371e3a231e2d78f3e90f3367c43c48b588ee18a20adc8e700de0ce4038815b069a0c8c45a85f50cb221e446f822f2196162c8d4415b8bea239c32c833900e201bc46388b50646233c30386a911ca164446d807b02b6239c23b88f511b211fc74248f58a5e40920adc8e7099e135c269815b11b211dc475c52f0b0d233e4738e1d11d5231e19c8879045e1874487891c917f048c25a4285a4ba0a1245bc6590cba2a52324c2cb0c9122ce29984b48eeb1dd418846cb869e400c36590ca9157094c44dc9670b89224612a8c38911305bc65c487f812a41121bec5fb06f9140e281845f244121de27481218a5e12d205fc121017d104624a84930071096620882591d0e10dc786486b8c3e159a430c4d309ba2aea42dc44708e121660e1858690a311dc8f043a18bf20e842c3483f80b20882414c51f1431202e23d86289007138c1ed47f98bd232e23f6c5f10b2e09842ec47e788c221fa3f2c09720611dee046877a8fc712e408541c7838e42ba3eed11b18791f668aa866c8fab01541e847cf8a46435a3e3c7c70f9e26d426989ac8f9f13542708b668f8f26ac5a984db16b51ef630f8e590bf11e5e04782ad21c91a0e2f485ed1669115e10991671bf10eee1a48a510776291c29190f313090eee3cb87bd0d1e1a2434184e91bfa11dc25a86410c9e45e4205845707751ef61a48a1f078a29ac2f4821323cd1ede33585510bf11ec629a8fa28f2f0d2489e8a6b0bd219f438e8df9143d1e4e30385fa8d37407434d430d869e287418647878bd226023bfc5e916951de62fc87110ec714d4813469b8f721db434d83848ec33cec7b082451ea11a6e34d85728eaf1a6c431475588c2107a3a7cf9706011d066e6837888af1a3c22b87548e7b00d401181408e6b05bc6f0830082a7054c09789ca8e57146c0b781271fee0632391c723024e3c0a391c9d5025e2612382c34f0f091c060938cc2838b19340e246f5939e178c4e946e98f5a1422324c6430c7619243279258830b061428746e786ba4572369d14f1869052e2f4814a874303fc1d046c38a2e1e5a13ec5e704f91b0628c8de28d4314a449646978bde231a2bbc0330aed1a061a39052832314940c8463188862032310c0e5191510ae179842a819f033c4fb4605807a37aa301c16110b1174e25b882884ff17bc13f45438be6150a2dec52b0f6103de07b8c7c8af717ac89f426998aa09a22bbc01f1f95158e2f5902e8a9b396c71c45478bde48e22a2c6572285150e1a292268a77178c84745058a4a4372280c21d044207dc71d44f981e631f225fc0f31d6912f602e9010821706c408544a984e236b2234c1c719d511363208fd8889706ec34c91d884830b3c12043f38a3e0f2426e88fc8577487c50382ba87c317cc61743dd869e37421edcfe91d590ed62ac8b7e852b17cc1798295244d052e2919126828f052c0a3906c87570d3485843a188b600321cec5f31fa50e363298ca086830dbc44f41fba26a07ea05bc345016d0cbe41383c521961fd449f87f286533d7c75082711ec50c9e2f185eb16090c86632850c863f1564504431b88ee13aa189cbd309c227920b3c14d02cd0bf61828ddd1c4107161938329059e071217cc2cf04850bc629a822c85c7162c8684285850a17e2164c34d247d0b0610a8d168577138c42442b789ae3ab215ac35522b90a5610e82210be64632148c58b0cca18c2146c659222d0a161cd8e590c3d06160bf81850392142213cce57085e395212cc4111e0d08ee06588b6847303cc05742378a4a12a211ac607200902d63bc86d107b202d403f423188aa107a114c1070de9086615d82470bbd07fe76f84431b7d07c602e8059035907b606280cf03c906be2f485e51899004e1a2801282cf049c0b387050601066e2f685e91645061e23088a28303453c622417d869e3c520b9c677201505c6305880a82bb196c32c8bfa82ab084c5684153825a049c51f41219f0e048427084e31791053e04c845f1a49052629b8c9082433e1c6038f8709be2f4208fceff1daa057c726411d896613aa05fc0bf13ea275426889e28203393c0808eaf02ca38da080c16302c238c205fc0bf2376273205fc4dd208102de179839a810b053426d8d8480ef11fc1e48523094500b64a487f51f1d004e2f98e3c8023073c2b2400f888a06ec394400d85a634a2003cfef05f100164d4835d136d000e001801101fa35b47374003802242dc0028e6b000639c418a832e800b000c738838f02aa388c0d780071cd207b400880e30196000c00680130d9e42041198307001e001473787931cda08d40168e6500ee333c11881b11ccd003e0038e6903da003400986cf210208cc73880030022038c0aa8e2300ca0484394838f001d004e0038e6902aa388c020800d00223b7c67a4007801a004406381551c46004c0428cf5016e1b3c0a48e75000e1cac8878781017e023c0488e6d1de639e205fc1551c4600440168cf5029239d467c80e300ca439408083e51cee) (ReplayFast.packedGroup 6 0x120c28d873480ef14a403b48db89b6134c4e748d98a4a1b220fdc6530cf207ea46bc2b1001d0d9e1b380e0881f11fc097840f0949234e1a28172919719742f4852722bd23062f48784917f138449d43098c0e17bc1848caa8d37136434d48bd8c0e0b7420b8cb0841f083c88043d78ca60f5a45cc413090605bc7ff84fa8e93135c3a4432f8b16196419746c782de1b1a34dc69b06010c26184806c82cf13640b348ab903e0a7a2e3c7c10dd6171a452c48d125e31b44a7489981963ed23dec3910f79224e4498899085e10a474c48999ed610dc74e401b803638a421484371c4d224e74f8f7708663db2447c5570bf106b681681ac911717e48c7861e910f0f14459487f878a45ec8df487b878a22fc180487983ba1722438c5590c6921be17b886e85df0bdc17781d50b92474c070486f8f9217248e9485783ba0382331c5310cc51f9632d915e800f001c3f24853800e21fa208c007082112f600384bc8f7b001c3de4469800e11a20a7c007029d05c60038170909b001c85d4847800e2262006c00700190e0600383809087001c6f4483d800e232a175c00705d520ee003925c8e27001c3894837800e21ba2e4c0070b9120ce0039212905f001c8db4175800e05d2415c0071a4d208e0038cea9043001c6954719800e1c6240fc0071905076600381d89003001c40047c9800e3fca070c00701c100e600380388f1f10a47f547658a46469a3a7c40f20191d2629b83da8cc7001c8ee46178aa2253c8f6850c8ba30b2c65545b598f2454c057454d800e0d1c296871b02e618cc1da8cab03ae4972265c0070cd6198a06ac6070aa201cc06a82dd0c8219ac13f8ccf129d130e09387488257148c1e4812b0c5618b43e48910889b052c80d421b89c2086a1f9c2130b160e9e87e8764874337e46ee8fec872709ac33382cb0c3d0dee0039001193641d2184c2cb0cea08140868d0280db2594036827e850b09344b24279882622aa10fc00703ae0a1210dc14b20e1043632092210a06282206cc0070822230401c40d58a521544325863f0a1217440394087870a409c1a6853505b901ee00384c280ef001c2a88855074201ce2a885fa80df4344839807680db165447b40638be21a42014c3910f1d009e67e8156803709e4712400b873e2432003c00b0806001c1f9807a800f001c4498007003620ac429887b105e149481b401b8016009c00d813900f614bc1fc84b48017002c00380d5104201bc0368063003600a44438221111632c421586592196162c2fa824d0fea1fec3f9901d0e8e1bdc2d985b506860bfc19e86b1021a085c1d3808680db21c4752888680170354003821b00da01cc20583c501b2197433787f5203a1f0c443883904a621c444785f123de194c299806f00163f4a10dc00701aa197433787f5099e0dec43d814b110d036632e866f0fee1fd480e8853106a42b4180812310f60dec497883d1086035e2f491e481ab001c44940c78bca3792038c24518d500ae7e68008800f01ec037800b000e0d1417985f3071a00ac487854d1e1e01c2015c06f068a031c00d853120ee0a52003c00708ee14bc2988f09003600ac1e88029043e009c09d882b114a3af476184370005001e00580d7018e006c01480d5066a086c43c80d90c4622946a0800680e301c40368309072638b41228e2e8727091c1258ec881ab0fcc06a80d98036009c09c8029043601bc0058623114a03644158cc707263aea06cc06f0016194c60040d58036009c1f981390052086c23b806f0016036406a80c710f22294184882b0ca613a449788f5072a159c7d4861720090fce0ed806e86af049c745430980e201b475b8e2b04923ae2134c9612219093e29588e28433420436784c683e713b420f41a3869e49147c4406f867201ba0adc349054104fe26b83da826302cc03f412b8bd20fca08fc5e91e7101be039811f00de20dc03d84e90256214443b412b823e21341e288432166211a037c11f02b604ac03d8131024601c4037813f099e213441d865b1d5a11fc3ff872103e614d410c82690346250c77841a3903e01cc037824f089e3bf40d1838484d303ac662424f80fe44bc6a18384843301cc037806d1c6e131472541f3899e3ab43ff87210fe61e7432d84cb070a068c2be8942827f213409f883a834701c4037834d06120c8c419413f8cb6134c75687ff0e4201c4037806d198a0e1416b834d04d104ae24b811f004e006c09581a3107604fc2698ed68347047c426412b899e04ac426411f80e601bc03680270036047c24b813f020233042be81a3123e04b47578ed3098a3b620d1c06f00da006c0138497027e0404267812d0257148c127411f82b60354039807100de01b4013801b034607cc09f88230202133c891811f11da3e3c3fa87ff203a1c841c2834d064622e418090f7029a0d5c0958efd1c6e3bc4221821883e7068c0ad806f00da0dec08081230e9e01bc036810102460c04038806f0e3a40743ff876d1f1e0e1445e834d0645068e0f9890303460dee274807a8347194c0ad80d5018e01c4037806d0202079c0ef81a30342065448f8f790bc20dec4698323089a0d344a791db12650dee037806d0202048c0ad83010e8a1d441ee41f382b601bc036837b120625cc0f981010246330a1bdc15b06f623620f9c4e903e50dee06b80d5018e01c403781e709d2)))) (q (q (ReplayFast.packedGroup 6 0x197433787f5203a0c043d087f30ea2254c7de804886af197433787f50f8614bc2678e8b024612d41e282531f7a2602188c109000a19740a5866f0fea4074188897f215a273429086f523450426002814b0212136c270865d06ae28f2084c1090296136c00284cf0a5e197433787f5203a302443d8d148213052c27184e1000a19740608357148103063b2814a800b052c00287070cba19bc3f987510fea40740c482ff0602254c02489cf093a17948d14049809219bc3fa87d10b1a246c68a820b0fd204241d180c10fc11c1e32e866f0fea407426783110ca60c040918fc50c8e2582188c65d0cde1fd480e87c3099e0c040918bc9172900160a580050e0e138426d865d0cde1ffc39087f30ea21fd480e82ff060205841888389048a2aaa383c14b0e0e1d9627184db0cba19bc3fa901d0f86133c601830102462f22002c14b07b6267c19987650ca62f8c4b08375000a370a3b2c9bf09ae26ea1edc14b133e0cde0a584db0cba0cdc1ed47078ca62f8c4b088fb06ea19e48d7802487b7052c27184db17390cde5cf81698cde1fd42c68d150fd20f14632414b829621fc54b8b4f02d22a4457a4169829621fc4d98a97169e19cc3ff87210ffa1c1c3fa901d066e05a45194337829621fc4d983370eca2d6219bc653029621fc54b833717063e044c48be307b521fe0a5887f1386265c32e866d0fe61d443fa901d159921fe43f814b0cba19b43f987510fea407451c830090ff243443f865d0cda1ffc39087f30ea21fd43a3901d02960bfc5538acd869e31d2553c1a3150d2a3e8f28acc931317cc1a489611fce2f0c1ba8dc2921b197433687f5203a21fc841814b066e24345f38df9156524362f9865d0cda1fd480e83490fe61d445f1890d131231d46fc8359189926265758ad722da2b7243fc14b1772052c553865d0cda1fd480e8df8829721fc0a5898918f226c20b4c389024e05a4182414b829621fc5474a918ce643ec3ff4a8f951e19cc3fa87ff0f861c845488ddf1c421e7c5794a9195263a9453b4a8f951a31e45a54169849605a20a5c87f029619cc3fa901d151e31e441a8a30951f20d4507414b90fe0cdc0a58a8f18f21d945ab4a8f866e21fc0a585f30ce61fd41a4890d0bca398c1d48b76829719cc3fa8a930bc61ae428f814b15222a3c2748c5498f316342f182131da131d632e82ff203209148d04c6d889a262a632c47d1bf925367f1894d0c510f3e12483ce921b0e344868c651ba921fe827887e98cb0ffc1284c55a06a37544b0490d871a191c6fe487f8cba19b43f9875110fe2a944e08b9f0cba0534188822f176d21fe32e85e322be144c43f8f8b121907fe1cf81fe847708ec40f4b0b9d622c2a4d7c8d1135d3026525883513b92f8e33a83e095e311dc578412b89ba04aa42dc0ef10b51b2e32c86ca89530394254432588be0c924ebc64313ad15de01a8576828f019c0a343bf8cba3eda114c16504510c961df832488470ab421146fd8a321bf25e0c9731781105620a8d0297230af470243db96ca2dec1ed8b9090ff19cc3fa901d0f86163443f82529793178c1298bc9078a144c25a4a39824e293c1ee8a38925b17cc1c641858a3e451a0a1c185084203740a1892c93af193c4eb894e979b0f14129449b8b1a345424d86b094b3149c28c8a58979340e48af865b0cba461c27189ac9413149c50446b58d6a457c397862b0cb619742cf8b60972b47248e54b9393de14844c04b8d8a4e29b25bfc5230a3e2ab25aac15920ae12447e246a189d2234424686a113be0f342104b53806a10824eac52713a92b9e5a98ae716a92d4e26e84d716a5249e2938523124d2da65bb852114612d4628d9006961b2d8426d89b086fb116422d837c95f3149c4c04af18aae23d21e7c2af120d01761e7805d09691f7684887dc95df197432c8b8095cf134c5af4aa197c613748854a958bca30e2530caef15f1297e291851917ad28fe2918a3e93ef19644fb4a498a3e4742523cbeb09c227fa502cbef09c2281251fc5271485251e5c68946946b148c5f54a2da2ea2c0250ec3350735286629385231491112e229844a9413147c53049ab8a4626aa503c527143527de32d865d16c51ba629486e88f8b1f1415046e98c7e1ba24f2c0f30549277e0c2892e93af15440e385f893ab146452a49d3827a000a4e8c20d21ed1ba632585510dd201ca4e5c5230a322c324dbc611083d26d61b7860f113d26ae2938a12921b2a748e08a9e90c3218448649a986960e3201dc03b173a134c5ca499d8a3e149c52f47c58f8a0a924c7c0cd01ba07922ccc5992411223e3358371111d236e46d8eef179525ce4b98bcd09b627424b9c4e109a6277a4b3c35521290f6e29e83da928f27bc26e89ce90670f3441949438bd20ea249dc5190b1a28b2499cd7321560a82471c8e317b91f763ee8c1e925b08b422f8184896712bc1fb84b2840b08142ed4185891a14ac0c281110a1d249e28c8a3e852b0d1414a492586e20dbc48e491f82de3e6248ec47308f20382487c5090d0e1942486caab09ae2ab2484c36f01c115962b281c90a1d20fe150883f0549240e028906291fb38d425748ed96661ae2473c6570a2a14e47f543138626134c26d89d691cb239460484e313c9239626b91c283f712340fd48e3917e27ba470c5411c0d237e11e846720091d2628a87488e6b) (q (ReplayFast.packedGroup 6 0x19dc2f8889a8327064c45389851d4a398c54548a99366457a453c193114e478c7718cb51501229e0ed91e30bd232644548a0c8327064c4c28ae1166e083445391370ed1229e0ed88a696d72fac2918a4797d627fc5239108914f064c5c68a6d130a404c4ff471794da2fac52390da832745cc3fa901d03261c5c0ed917519811c5e0c9871722e61fd480e86570bda32848af84e9140e275410691708e2f45cc3fa901d22ea2daa0c9cce70ca6229c595851f03260d1c2998ca71489064e4538b2b0a3e45cc3fe87110fea1c5c6508a291346049c27181930ae9229e4538cc309d214bc32985e11666329c23b8397179d339e587852322e61fd43ca89a3201a2c6266fc53302e5337637182fe998b2adc0958ada96d72abc2918b6a9987076c4548a2899832b4c65ac51f16d5329e0b98b32906b20d45144ca1a2761ae264dc987106a283264cc5e91cc519264688648992f39445794c91868e2872524cf8114911d861cd82410ec2102448b4c8b812a02642864c878bd23402641c3471261277e2f4841d0bda2cac2828a28832710ec0c94927a1b2185c493464588fe1ac2086c10d0bad071632586450389050e4ef892f11a20ecc0a141ad8a66007c09b81ac98f338cc4ac850a98eb070c40f4323a40e46441914c6d8fd209aa568cad1111228824fcc12313f13196563915e98ab0fe41fe85869813197485f40a1845e08340508e90980b0cd448b4bf1a22a45d243cc1d510f12f3e3148859179307740b84bc38aaa215a22dc45b08ce161a5d8c1c901c12e8610687a09723149c5084b7b8bda2bca5b5c65722be25962f48964934314a428549658bda2a0a346c9a1232903ee16f80fa8b2b1a3445a40fb81f60a921dec5950c0e0ef44b2405580aa3eea5b2c45b08b218d25aeca1f01422a2230cc6750f92186443846a78c0e247431445c78b8e3882309c5f30d4e1aa41bd41f183e21eba308c6130c2203825accad316ab495455e43378be60cda563c51f158d2a8e5528aa302562a72441c5e511052d4e2f78d76969f19d46ae8392962f19746c74b0d8a4e146452d4b0b96222c742688b2e95eb2e0c5ac812b16f52b9e83f8be8823f0f2408f48bd917a181c566c36b06da2a9e48e8cb08d8f2b2450d8abd0d8e2b4a4d0d1c71342136c58b4a97952e138c26b898c952f2aec26d8990847f268c26d8b18840308fc2df820104fd2a464308ad91586134455a4a538c0e17bc4b285d70c7e1742520c36d02fd27ce60284db13e528f65358521187517461bb85d11095273e16989ce9473149c5384a33969a313a425c607109632aa517cc0f17d22ec461d4997932e312a1e1c4610bf50b461e180388487090c17c82d094472d4c432437780ea0ddc30f49f9849e0ff449745db8bb2176c2ca841e936f156c67640f58be203d42ee85d9004626da425c84b0bf523de35188f70bad275e32c89f8882305c42ec43c388220f0a4c2c5e91309273e84392570a150ef647b841f0c6a03741de49cd880212b24e1c65b0cb2302a4d9c62b1f910c2630383090bf526be1a78d82933f17a433e49858bda2cda12cc9850a4227d200dc2e50036057c12c499784aa2cd24c4cbf117da17dc5fa49318cf224c220ec5e913110f0e20e83c281eb03d415049898bda2c3a4bfd1a3170d25ee2f68e028eb31d6461446d3a32e142a0c0d14f03021b4c29b8c1c92f300dc91b48f9932631b44cc42e585ca23e476e4977848e2e42486cc690a91226e2978fd290ff3d440b18ef090f717642ed809900f521461b5838080fb0b9c8d9807c8fd3032c06d81e08f8f226c7104003807e00f400145c39c8a39842e18e5c8a83303c6138541189d1d962628f748e0f037c88e40778cd601da37ac51f0a32149c52946b58a4e288a324c52f096a11dc47d885110b23e52317cc1109b627fa30bc88f0cd614a42a88073064211842108617006a05fa2f3c66b00e5030624680c10766143a2cfc6590cb62e82168c2d10c3d138628f8b6a894f44145ab449d95ce40e21edc62f094d0a9e269844c8127025c04982a6874717cc6d143578a3e457a19bc8110e323acc07043118c86199c324861e82d3275c328414b8b1a167c8be86b081831234898822c800b052c00280c11366136c5b240c1800a03040a58bc70cba19bc3fa901d0fee133c1808123125e27ac06b89fa8183052c27184e109b6001432e84cf180a2f3c5aa866f0fea40740608835149d030626783330602048c459804988020402002c14b000a1f1c00280c11362052c26789ad0cb601244bb85e31a2a457c1e2851b135d01260608005029626b432d89b10bc6133c68a80490a320f144d740c18182052c00284db145e149c58685e313ee457a060c14b000a1f1c0a5800509b6133c58685e3009214645ae892f11a2048c1e28f8280931ad480383c5024622ca002c65d0cde1fd480e8049000a052c47985e72346030424e8300818301240a5800511e6030432e866f0fea40748ba898a81830014024814b07b6138426d865d0cde1fd43a38b0a80930304002814b0cba19bc3fa901d0fee133c599804906024794091892f13d103060a580c109b60cdc32e866f0fe63e443fa8005166623ec29a8cb502d2304435c85190aa22fe20b4c65d02d109e61e48278821325e4269897a800b00140a5810906220d5c32e866f0fea4074180885d0093) (ReplayFast.packedGroup 6 0x18bc7db46c98bda28a21dfc4db077d1ad629186b48d8f05d445545b5825a1d3a188c2030621030629580c0805341ac014418f8492063a2a6c67507ad0c96325832486f717cc1bd421f868a087a225d1571b19103e15f844a858b149420742558cf2243a014c2c50051036664580d8831f110c44641538312054a094c86120710286320920480eb063c050834704aa237c4da807503a20cda03ac18f0142095446f9005046a04a403a854d223216d436381d1105d1b1e59989291cc620b443a45b596661b1c28f903922be138c4eb454d868e0744296882f1b62228212ac18f014209542f982f31b3a1a04648836d0b922b3212ac18f04aa028404e81d10967075c2e44255825209542a685b5166612cc45b8c648b6b09540948aef0b691b1e3718b2b183e30e44488dc88a9b063c4fb80a10a5a04a412a854d069a0224815816b0d421564360c1d710751a8686f85fa8c3345ac3fa454d81122ccc648861f0c6619542a685b51cc631922dacb330326147c5ca85958dc61f622a6c34703a214b430c4255831e028438d85ef0b6a17bc2a68c910c3e0b7431f88f712f201b2094c1db014302840c78543025208f446f89b518e904a60c780a10252095441485950b7322dc8614595831e0284094825515a6286c2828aaf00261b1a12ac0a105e6150c3da842b0b7e3012094cd9d10f211dc65840a1831e02840948255046a2ccc2ca88291d4a25b45424595846a12ce5998e6284ab063c09483690f6e08f429a90050bea028411a8255042a084c8a28a7d12762a1a12ac23506d21edc11e853521da0a346098a0114de30ac0938734825304a40508c9912ca20a475291a314ed04a609480a1031e12cc1a68595042a471412a828d15c5165653b8a7d193635ec4c344b3811216e2094c18f014212cc32e8ddf04aa43b409444b3831e028412a80890b720db41b5859505821fd433684b31f162f1a2cac18f06d60db404484b3011221e468e8595066a23cc3b045b9831e21e431a85550aae1f242ca8a1c84ab02242f782550b6b0db41b58d1d0d4d12ce5e188fa84ab0b742ab886f08ee2d4a050c18f0142095411a8b3316b244ec599915f0cfa196438e917516610956050913b04aa25948d18a9284ab44ec12a865d15e6377c2f6876884ab095489d915e84ab19bc3fa901d22ea20d4643419395de457a050c0a1031e064c30b89b5111e237c42b884512561cac433423f89061bf20c9c18f0142064c5418add140e286c12a85b9157a22e43508ac883272bbc0c9823f041a45d43ec8745099e1e9c89288a50966136c47d853513f61b044f444b3949630345fc816f1dd108fe514823f1f6e268a0c9ca3f0966064c2da88db13a116d658c86c9161d02860c78675046a181c2f785b501420e341cb8594814328fc05085b994362af43648aae814328fc2598201014112ce5188b570d922d82050ca3f0142064e5148a431496134c4e840a183261b2458780a117c9064e58c80a11815063e259818f032622ec3c385b9035e398c56d8aeb0a3e401c81c8df10246221e26788868b7330f489b85b88f0f064c0c784b30f0e24366628213035e24342c68aa11da12436621812b17e522ee0c9818f096624345328adb035e22ea486c90d035e398a486ca65187a16e60d785b891f334542d6c7f50fe60f1449f419383b616b42598193144217a42938825a3f6457a0c9c193031e32842d6818f096632645108ab715d604bc41290d28b5b063c259819315c2076c2d6478789662daa2d6c1af14da2e3465090cd17d5063e2598193068a063c2d68787117e194c66f48bf9932331245dd00f15891e1e2d684b314ca063c0c9842b049a1e1c00985e91cc62b423c3cc9914422adc2828ada8b5b076c259819315ae063c50c85e90b5a084c4b48ab70d922b122d6d1e7051a0f245f7418f8966064c2d68c3d226e063a2dcd00f1821063e2f886770856150c126809b031e29b41eb8a46831f14145f58013185205bc1a1875f0dfe063a2d6c4b3032617c433b8345071a2daa259c5ad03260d142f982f30856150c05385b90ca614cc1f0801302e6191c8898025069a489470e80330bea18a4259840307f222ea2dcc5b90b5a076c45f91730fea1e1c32b85e906ad1e1e3e1878711c7148c88348bf832616b40ed85b9117e10ac12f85f30d0236741798c830c6e1a5c0e880e0917f2f54862478797be44ac55645b9832616b40ed83450b72194c299890d002605cc5698ac713262b7427191108b73064c2a182df0b5a17cc0ed82f322e61fcc7c889470b72239c3c388e30cae27a445f8bd691c7320c27588a7991a36dc1258d568f0f195c55788bf11f116e632b88e28b5b16b40c9842b049a1e1c2f485b88f0f45cc3fe87112276329c0098a45114e29743c38a5509c62542453d1730fea1d1c80e83010686049c4c145b9948a398c41445ad8b5a064c2a187b505e617cc8b987f70fea0d142f48cb50ca6229c1c680131942444c54785b91f7a104c50b4cb58bd2398c4d58a448b5b064c2a187b50be60d146538653114e0e340098ca10b5a2b240b78a1a994f2174697490d8a66194c1a282f30856150c0b983e120860b7c4864ca1868a17cc179842b0a860e3482187b5121b24342b64ad78ca6229a4f9c9f309ae138c4f04a8b95ae04ac55949b38c5206ac20184b091cf382c87488e6914f))) (q (ReplayFast.packedGroup 6 0x17cc0ad45bb890616ea40dc08f11591fb60eb80e08fbb45443edcadf041a2cd23bac22f0eea45d216dc20700e909f616d827c8917162c17f874b0dda17a42d0427d841a09f424591748f4f35fc2b085868f4717948734787927a1a7a3bfc9171331000e001807e8ec32aa41aa8aec8eb301ac048844921c9091615782451d9d1d5e53c9099041a2c023a7c787110e40e238bc00d00091c1e6168b73045e2b3a35ac6b50fba3042374c5e90ec11b8e10a88ae8da7032c064837281cf039c3cb46c98df241bc262844f21723c5a0f8c29b03e11ad63ee87588d6715f443289a085f70bec7fc43238cd60da4191823c8d4f14b4369469788122732324cf11134d18f60458e40826b190409a462d910a12ba315cf4b089e3d4a30ac5d50c29180e0ed80be8b370d246178e3d0b3517464f287c48b7714dc37e45b98b221bf22d6c591194516962f786770a5e194c23b84e918022f3a2cdc55d0b75163e1e4898a8ad70854109898685a3232436941cb8a3e30fa09ac64b0c9e072a03dc24f026e04d403d82d08a37148c08f44b1903e0a92231c47f0cca1aca208c66b06110f0e2f7841081b3098406c40638cee018a0d6c0a703590efe0b88aa686f729245bf436d906620f2164c6410c960b2206cc52d16e203621acc14f07850d0e23184650c690c3e31e905a845700dc830400d810e003403a82f11b260bcc2f98c9106d60db4353822b0d4a2b32115c5f305e60e044ec81f70725089e1b6836b10760e0431f8696801b021c113853300ea0bc46c982f307c232440eb86470e0e003465883f9080612b2113c08705e20bcc1a180751922081c1a68359121a195c8b98e1d1d1e1fd43f984530f8640743a88e2115162bd42f491a1060644047ce85a512a60c3c1158227009604142c785ff0fb642d43578603089a23fa1acc1db010d0d0e04382f105e632441a681db03ae0d0c2fa8e1d117d0d0e1a385f305e632c43f6847302ea20fa178c21d00e90b262e8827e850b23e433741938326145428d8a2683272c842908a2482fb02dc6ce81c10fd23f4448e8615196105a60ea8bc8828713a432441298cba45dc03b40f58bd201dc10388a8817722f410e408780ee02161038f7080ef01d40f18077050a021405d8087147e2754293861714da0bc48b940878176021404387e5010e291403b8c11181a20148af86eb0c5603d205dc08500ee19dc0948a3f13aa0d0c5c6866b017504a603b808702521f94803812713b904a63f28a4a810b021403b8527010e064a042c07500ee0a140028a31149604a44ea808501aa2e32042c07706b2021457c412980ee28c40438704821b192c086408780ea01dc33d817d06f61794258924f010e30340d78a950cd6135c3ab813e810f01dc2f2817d06f601d433d84b1249e050c2f081290ad6196c46c866f0fea1ff43ff87470e221c8404383bf0cd601d44da816919560b241de40878e2e251c0438bdc8ad701dc6088c030cd614146558bcb069a05a440d816f17f104a603a807702fa0dec258924f13be0d2c0948984828729745258a6914da19ac3038cab0bf60d3429a8142896328dc5cf8bb30cb615ac4e0437b80ee17940be83430bda0dec6068a690cb63a2c09389fa86f701dc03a867706f612c40928c11077f196c371437b8cf601dc1df81250e2d0d0e32b866f249a0a12178c7f31f221fd43a38a4b24762384703816b05e22952142c07700ea28dc5cf865b1d16049c4e0417d86f60a1403a807715de001433787fd0ffe1c443908343249e05f45b08b77170e0f1e26b8086868723148278a30850b0dec03a800500ee2bbc1e3867b0cde1fd43a3916f249e05f45b08b8701aa2db4241816f09f60d0c2068284896317844d443c780ee05f451843bf80ee1b2420e88d916310dee03a8077146e2e7c3bf83bf1381085e522897e8417223c33586110bf6227c2aa890882d336c4335860719560ed41b88719124a18a20a1c67b0bc2196c26b9019202a3faa094c66b0f4d0496335888f0c0e1c6c1bd40778bd216e403b8825024a04a428c81690dea28240a184cf0ce637b43fa81230f861d3a0b4c61702ba29643378d150b1a16b2094c12500ee17a473190070f0e048c1e2824f22be18b432d8ac1142a247c55c4125904a01dc2dc89270b7217a44898e63104a01dc3c383c90b36457c40290390dd62acc43080f58c5a19ac30b815d082643ac7d140778bd216e4731882500ee149c28c89ab105219ac33b8a170177194c24686e902d101de41285e91cc61ad43c39007078a0f241e3812300ee093c197915f2072196c26784b509621a3c32580f5149a2fec126888880ef16e480389130416085c13685b722be19f481c871f09fa284c09381250252133c32d856900ee13940ae87a302de43d43568cb90176096a412c5e9105a20942938519105e0cbc52b899d0bd20cbc293848d1fb6048c6978a72905f493c50c48258bd2398c52288248d6b17a47318075069616e4417866b0f4e3a942f486b50f0e0f2453d482f8bd23a944178527141920be7528a45163e457a416cc9900ea2e442f4859f22bd0dee4da837b0bf51e9e32985ef1c7a0c222dccc990f4e16e42938a0f069e25d450a814d162d1e9e03a87a715190ef61de827e8f4f01d44658a108f0f457c3158d9a8ec317b4595474f979a093a39ac7b518fa102a371ca6d13fe) (q (ReplayFast.packedGroup 6 0x2f40f085811ea220543bf40bd8162047407381c1037e0b4477881e302be0a3c60d8eca8163047407381f105a21ed472180b1002e04740f882d103be07f405980bd06fe35a46b380e70f6a09b47ae829b05323d1448b82e110590b4607382df037e3bc408e8e4310fe057c765829389d204f20fec1f1023a039c0ea87b51c8607f4058d08901623b2c00f815f02ae3bc20fecd691ace005c073811d03e207543da8e4301da0dfc18e8f4b088601ac14d8f5d1e3a0a4c14c81fc83e3039c16f8017023a07840df8ef10382078c0738e4302be3b2c05b9088823b0c747a5844300d6039c00b8d671ad2067c0cb81a71d963c641ce8e4302be059401f8ef11ea206fc0f881e705a2099488f813502390b4600b81bf03ce06d40d98f531e8e46445c7836902360b442ae426586fe390c076808d1ace35a4132838b18023d1c7a2833b05623d0c2ef9093122d099602d80170eee3c7462e8ccd052607f67a2891712de3d0a0f8c0e7033e3b2c1ce8e4302ca3d4407681971e3206940d3831d1e96110c03580171ace35a42be8f530d2206d40f88f4900b61ddc666910d105a3d14149912f0f2e3d0a0f8c0e7033e3b2c1ce8e430ad200fc18e8f4b03fa168c6b480e7034e359c0d28691073a067c0cb8f1904ca07c47a18917067600a47a341fd81da110c0fe439d85be039a18ec0e705be039c18e80ab1d950c76721816507e23d42185c4011e910b662008e4281cf1a3c7a484011c86071c34780e68407043c46741f9873a08720e3cf5110fe05948c48eca82334614778411385be3a52051c4291e9d005e06480cb019a207c74a801701fe3d3c21b842f1e92228c7a6401781fe3d3c27680a302323c640798e9503163b2c00b805f1051005e00b84ed0146046478c80f31d2a062c765811303f208b43ef41198146062400b80c9215d028e07f8f4f03f23d4c222801701c603cc74a808b01f203f47218f4500ca00f410181191de20b646cc8f190872071c0518f4711ae1b6a16cc03d00ca022c386870f225e1b84185860505b2028a0e3c0fd1e8a03e47218017038e10e40ca873f02be3b2a08cc1192309080e0fc8f53002e06d40dc81bb1e323bc47a3831d19a507e600b864d0c8603246b38d6901f2390c21d8f4903f2009c1fe887e83f310ec7a480c5019a032c4158f450192207c74a80f91c86005c321864f01fe3d3c6b38d690c421b3c396842f1e9a0ecc1ef91ab1e3216dc0fc873f03163b2c089805f007212f41018f1d19b23d0a0fcc017019609b413b82711e3a3d0c0fc82628877033406580c9103e1daa21cc0170c86193c0658d6704da09c42258f42802f1edc06280cd002e032c4158f4501f2390c04580650a6a03fc7a780e3085e10e421d84371e9a3d241d9895907be16dc78c85cd1eaa111c15985150c421b3c39387290c0217fc0d9865e8a2b03e472185151ea221fc0b287731d95173600b80ff1e9e10bc7a684371e920ecc1ef8f1912b235fc28190691ace35a43bd87ad0b9a3d0c32886a3105d1dce0648772905f359c6b4833b1e8e0e2c4e74829886e3d223b5ce9501fe10dc7a74515802e03cc74a80ff1e9e10bc7a684371e92256406280cd019620ac5a98362802f145400b473387e23d2a28ac0c90196033407f8f4f1ea6207c74a856f1ea210dc073c3fd1e91005e07f8f4f1ea61dac7a580f31d2a1cd428a80fd1e8a022c03580ff1e9e111407180cd019210dc3bd8f491e860ecc45182ad084216dc00b90f50e6641f444e81b51de23cc478c401784e20ab41d9806b04b633640f580171e3a211c24a882901ce06d40dc8f19022e3bc2414d0e107b2131463887e7a3123bc23bdc4370fce0ecc7a445159eaa20a4045806b01fe3d3c22280e30566216c3c687290ef606e428a482d9c86245c4618f1c905303f47a24825885e3a523b5c76b0f6f03cc74a477f82ca3b2a3b5c0ff1e9e10dc3b2c3e71e911cd62178f4c8d1f10dc74a45a388523d3228acf1911923bc2232c2db05fd0dee1bd923c87b70b5c3b5833c81b317c41a482a90546029c06c43779426049c4c543119046001c43541cb869205ca080c1010ad2072a0adc67d0e3e1da41038fa7067a0b5c126815a820330fc1bb8311069a04045df8963069e0d545c58c530f6e181c307860d185a314460a81d90906247c538437786220d340808bbf069e0d545c5889f18a50c466238ae502022efc1098d1a860705cc929869085cb0c0c141874d0b461c241ed42398a6e145413a41018202072e0e58ae5099a311a080c1db04722cec2f68a391f8e08e40808b3a847328e45388a03024e0c043a686ff031a05bc616801317da43cc60a4187a08626d418888df047a0e4c1bb832d039a07dc40f8542820345d457240b99ef61d94782405591d6161c298882500aa119409e80770a521a3c34582e5030e024c30e82a90ba20fd407982cd1ae6207c05c81d5067204043bf41878b0e14a44758531104a01541728fb1047204f403b818685cb119409e807708161c8c07c87b51f72008c20f82e488cb04f403b80cd08ca118439a81878e460b9202ac5870a52061c29884f911d604f441280770d1e1a2c2b4861d055201541f387230fba3afc75c8ec31d8a3b1c7158ec1089e03ac25b8fb30f75209630e85870a621a3c34588eb0456087443e85d103ee08840299133081507ce0f9817682b7) (ReplayFast.packedGroup 6 0xfac01540578056232477880a91ea600247658105008a3d240588f4f0e66110c78b84c50e061e04406404587fa00ae02f802b008a0fa47a4404580ae062401583b908ba026c78c80451ea606d40048ecb020e3d4405887e10de6030c0f9405780ae3a5402f804f002e41da015c0571d2a017c027801720ee01147a98f511e96017c0048ecb01363c6408380b1031200ac185405f808a3d4c02b8e951ea210346b38d691c86017c08580eb1e9e3d141f6880f1e9602cc0d381a50c4902ce25b80091d9602c407b80771e92127c0e385d2808b117c0048ecb01363c6408380571d2a3d440588017022a3d2402280af221a1ecc0c480231c861f84114841f0de602cc27687f0808b002476581151e92012c04d8f19020e023402b8e950162005c13681170046013c02c91ab1c863c742db8065029e0aac12f8f4303de096c398912f0d5e3cd41cf80451e9d045e08a8f490a06117c0048ecb01363c6408380571d2a3d4405880171ace35a483b81890fc21bcc06181a7022e44642bb83c109da05dc0d881b31de23d1c4038158822f0d246b38062822b015c74a80171ace31748348959039631f2085ce4301da017a04dc1bd002e015c74a809b20ee007c0bf409b80ae065c74a40579ea202640048ecb0162045472180e50c42026c78c818b0452042c00180571e91026e08a840d01363d4c28384170005045620380028137390c072805f9ea23d340048ecb1c8600fc058805f05c23d3a02fc0091d96390c01f80b100fe1b3c83783f91ea23d242e9895f1e9501161f68f4a80073d3c4148f4f0e6a000c02f8f511e9e002476580450162026c7a9856f088a2a6c0a8409b80060ec40a88099016218847d883df0229000e02f8f4f01d200247658045013602c42178f4d01320ecc08b906907be140c6bf8f19095e13b409d8e430216000a09dc3b30fa9045e7a78f4b08863d440588f530ade2a6c16c405f9e9e20a41ff8f4f01d202c472184371e92188436786d9085e1b747a6809907ca3d2c22184710ad2017c7a9854b1afe045678c84ed0215017e074844308e202c43648ef1230a045c02f410b80123b2c0c581070d9e1b4406190ff021605da088c0091d963c640c58e4301ca3d2421b8229051e3d3a085c0091d96062c00b81b503663d4c7a3845f02ea208408a405f886e3d240048ecb1e32062c05885690802390c39f826d037e002400b842702ae25040f081e7003e1ebc191852d03f9015e27685608057174c8d687e0801300ac02b8f4900be11dc004405f82763d3a02bc05702be3d3c1fd8e43005603dc74a819f1e96017c7a880b10c421b3c36a86f90d7e06a424b8141021e04447788f190976042a0d4c0571ea200242b480b119de1f9a0afc19f02be06a402f83d0835300ac39e415f8056005c0af83b31e9a31f4412415f892e3d2c2008e4300ae057c7a8419f833e0f8c7a7419f833e3a541d8842f24323d320cfc0170056205202bc009052600ae6b48d67001200ac74a801700ae09a20a8c3e91c8504567a184a91e8900ae8bc802b1e920624004819503a6076c78c87e7016206c408a857f0b0a3d4c7a887e30df641ec6cc84ed09e615847a641159c860394032808b1e9e0454055844307ce3d2a08ace4301621b3c31040ab836202c437c87290d2a0aac1ad830706e63d1a015c009086e11dc7a740098536062400480b100563a5420386271c863d1408a873e80570a6c004805719ca06ac6b38d69035100260f8819f1e92017c8268ef11e9e00ac7a881e91ea6067c7a480b102a23d2c25d84011c860a640048fcd02163c642838f4d017a02aa101c46701c105460cf8764802b41bc37c83d9002a05420f4c1f103d23bc4087819f24163d220f4c02b1ea212e41018f4e833f07a47a9802b1ea23d3c0cf8ef10972080e2b780b113b5067e00b81bf033d07a600b81c31e9e067e16881e08277005c21b88151d2900ae7a781f10162005c18e8f4900be0ffc1f28e431e96067c1f7813b03d23d4c0818ef1098a00ac78b419f9e9e390c7a580b10312067c0ca8e951e32188436780c3085e3d34467820302063bc40d886c902ee36247a9431d83e204f4168c19f0d1d0a6e0f8813c853302c40048fcd021645fc78c41f185323d440f88f4f063a3d24468833b1e960b4421b829b1d290cee2148fb11e990a6e14c831d11a23d247a881f11e9e125c058833b1e960fd47218f350daa1afc14d84e486770c747a482991ea207c47a7849701620f4c318840b0efa1afc272856f1ea6070c0cf8e5e863b0a647a881f11e9e125c1e6840107ce390c7a5815f81560b4405886210daa1afc36786f9017a13947a6856f1ea646241ef815f1de10b86222856f15350b4625b84bb1ea6464c778429b8ade3f947a9429983e23d3c2558f49086e02aa0f8c3f903e23d347a4829908663a5214cc3f9080623440fe801700ae20545f1878a83e307c4147c4031ea107f6058855d13da3d4a0f8c45507f2133c468841f24423ec401a84ad1e9607c425d84b71de246447a941f183563a547a58f490162101c30d8e431eaa188422886cf20de2032055c0ab1d29071e24c84e682bf042c78c411d897602f63628620816302c472180bd038d04561368277043a3c72058c0b1080e3d3a073c13d0272045425640bd8162100c7a740b181ce02c416f8e42816302c408e80e7002e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c1b980df059e077c03183330332000414e85af23063dbc74d84371ed1045608881c1003e1e92089c1c1003e035400285510a5219e403986410c6614244a7895f19a6333c3698d1d06e6037c19981df00c6258405c83291639044600f80d510aa154429485f90c6a1904306860f0a12253c0ec8a2281071c8c043885c80c7065c11d401f90aa154400f81d50e2607743cd80e0803f037406680df003e154411e852903b60c84057845508c20d642c386350c821acc1c7839100660be447a8409213601dc48b8b5d0105007e2a885290222076c089850900c6037420d846102fe18d4019801f097e0e449128fe1053d018e294855103b621541a2811500c618cc38985f8822b14a42a881110226288c28441138c82125452085f882231544294894f0a1a1a8431c849308c2234c210410b8ab211842de410984262b3a083d14d2026296a072c0e513fa042408580e5020e13a412c8768821703942f489fc820f03944fe85e901ca14cc4f184e913ea041c2f98be3141614f41f0859b0c8e1a5a084c2131331041e27480e50c92490c4fa40e581ca133c33987f5020e0424085898113ba45bc80e87a913d2004c088410b8212041c4ee80e50ca614cc1a3817313f6179492a4109820e277407284cf0ce61fcc7c889c102120ad44ff4109899e13a407281070212277408586730fea40745f18111934645d44c9410b938219cc3fe871117262604813905110c614d41d589fe8213042408381291361042608380e5021226c44ee82b71f26042c37389fe821715342f092548213041c07284cf0ce61fd43f987ff13ba26c44e087471f221c848b287a113fe2f8c0d189a2820f039426780f70ce504165f18c870ad6244a07bc9430fe9039627489ef0bd2398c4c840c3a49619f205ec61d0c6902d62d48fab0c5102ce2939240816316042bc80548157377c53b8215152502a68818ae1041a2cda051ca7514d63e2c50f409b8fba350200bc56b002d025e10385c681071c8c4e9407f90c619cc1a687790ff9017e1178000809f00bc04b801d0132088c2f885dc80972ab45ee8c9917c100ae0159172806b0bcc2f9834506d2237c11e866b136a08d40e18187096100ae3fa901d08c900661ee87531d61005e4d1820d13250026298807680072a2457487dd2461000600b8f4900020f8c7a7802b1e9a10bc74a84f90762016c05880031c860024765803f01da01fc3688873031212fc78c81070266125c1e84017800200ac7a6842907da3d3a001c00107d23d240158f4d080e028a000c0091d9602c400c80170002000c1fd8f49080a3d44459849f1391000e72180091d9600fc0008017003200ac7a68f4b074a01ac04880b11ace35a405e87bb016a3a543c081970db23c6404189b9020e03ac3568f4504120edc78e80590b9d00060018e951e9e000402580ed0069012e0158f4d00323d2c3dd87810db2000c74a800100123b2c05889b9006b10947214017802e013c7a740178002109c00b85850002359c6b4804a802f00040df801703c1006600081bf002e00640f08035003200040df8d671ad2447c025c1350095013e0158f4d08523d2421784f91d29012e0048fc51ea200ac76580b111923c647198723021205bc4e24035803200040df802b1e9a002476580b1002e4614464811b07de078478c8f530a2213cc4be84e902a5006600081bf00563d340048ecb0162062400c8e43007e00d48c2809b1192046c88f8f19009615f42c28f531e9e06d427980ed10bd012e00b804f03cd00d60008f4b1ea212dc7a98035003e464201acf4b1ea212dc7a98019000206fc6b38d69006a012c88f88c9026a013e19186a703f9012e00c8f4b1ea212dc7a98035000206fc00b81e6806b00040df80091ace35a4298857f223e055c2058135006a18b41e840199746000200ac4670d5247aa000c0091d963bc40158f4d1e96112405880011e9e00647a484331d2a0054721804b09760a3a025c04b101a1df43c08fcd0db204c4914401580123b2c082802b1e9a1124058804f0f6a12fc20281891e323d440d884bb0fc2005437940199de200047a78f4b00323a5402f83fb1c85017e0158f4d01620fdc08e8f5080333bc40008f4f1ace35a43f580f680030024765810500563d347a583a500d602440588017085e10a474a8f4900b613e462e84bf0312069c78c81b100be03b40778e431e8a0ffc14482971ea23d0c78e84bb000207bc00c405f8362002476581051e9600ac7a6805f0df642d483d875902ee0aac2798f530386207c2338f5505660ae47a282891e85017e0d880091d9604140158f4d1e9611240358091016248a478b84bb1ea63d440e183ff1c8600fc03f826501561b3a02bc5650ab901163da89610f6500ae015840300563d3c39980b1008a3d2402f8e431e6a44bc076806500ae3a54015801701523bc48c288c9037e447c00f8f19011a02cc0da81b31ea63d1c22f814f06de0d8a059c4430132005c87282ab01c211847aa881b05663d0c6998f448153110c015809b016201147a4805f1c863cd436786f9225e03b403280171e2e3d4c2be854b029e3c64155808d0362439204dc0091d96040c082811880bf044c02bc02b008a015c00184050221015e045802b00123b2c05888c91de204140548f530372015c41b82ab00be3d2c31584c519c203942048e4280bf) (ReplayFast.packedGroup 6 0x66c3a3872117c60d247668b6d0cd6227c49281c4845330942f2915f0cb2308a111c2ff0e3a1ffc0ae866e843f087c2f482232292457c32c8baa843f088c01d866b136a087c38d8cab077a0d34492824d07b62d4a10fcea50bd2244c1038077043e2f8c1bd815d22bd088e752815d0cde1fd480e82ff040e01dc11180050bd2087c33589b5102240040ec422388ee19d45a9914500a225820e2ccab16a60d3416b9019070e19640e2421f964e087c3f28b14843f16344e5815d0509055661a8c2902aa3dc2101c20304e609dc6c342039a7209c469e41fd8426312a0d1c12f21f1067e3358191866a02f2085c5590ab61f2205ec0bd0cd6067c000839b01fa042c0c880b7015f02bc10e807502021f741178b5d1d25064607e866b013a19044db85c910e21f22085c0bd003e19ac0cf80010c66042c64185e1022600340c8925516c1044e0808b8508ae2a62085c0bd003e19ac0cf80010736042c0898b8515322d9c10982030c4638f2085c01f01fa19ac006819116c228c45b4813f09ae242c29a8b570c6a08b408582c710a502f6335839b013a0bbc05e4191986e2b4c1178b76817b06441cd8535017906460fe821f0cd6067c05b8a890322068c0008707044620e456f422389061c741488ade843f19ac0cf800103fa02dc0c881a3045e2bdc106821d1e7a3efc3518343118d080e5ad8203025a0242101c59d060907f6335819f016e06440d1800103fa08bc10184e1027d080e335819f016e06440d181fd000208bc0068b7683fb19ac05b8191001a2b4c563813e834719ac080800d03fa068c56a8749159507f65bc874916dd068e0808c370e92135c4e88b248323067c0c88101157e2c6c5d08b628323068c006819083472d9c02f8ac28323068c5b0414988b22ec204fcc4f003e30ea048c9fd0bd2005c109808f85fe1d2c37690c70201023629f85fd1031022e04588690fea19bc32d808d011e220448a82132011022e4aa808b10da023404785270ff1022e04581fd0e6d022e04888b1029223a40458955013e2252048c4fd224a0244482852303222012048c20309fa1d7c3858091126a19e40c483bb1259024604680911242120c28c84fa8407252c046808f0a3e32e40c8c5e912a905264aa8149043e25aa0a4c1491162022c04784fd0eba12242b189548293052456b890503221d7c27e4191840621b4046808b0dfe064210fc91b0e2a1f5a101c1db0293213c101894b126a02440a4892084072554048808b011e13f43ae84890dde158c4588013120a0dec21e41fda24a13f201cc491091a123c049815f007100ee00681fd040600ec1bd821e8407080c0fe800d0446135c26d89be844700340fe918b0fea4074111914913f20c02111c00d03fa087e8c591070fe9080e00681fd168a2e742f4851f1376138c64e41fd83fa080c5af8943135a1fd42718672840717a432e835703fa17a47318aba83fb17a492a8203043207f419789f08433136c0a689ae840707f41978b7883fb17a41bd91a3093907ce0e887ec83e30d941b3402f8126088200ec01d005d07be2f982f30ba107a619a821e83ab463415441d3888211c20c5c123024e473c0c541c7912e017c46a4093806e071a017c02f0125071e2f8859704c2071a049c68b0442024a0e3c5d90eaa17720e2c4dd17b1031606480cb018a0bdc48e8b52837b335466b86908363070c10141ad8a46084c2f483c905c9052e109814a83530dec7e441a785be1efc15441a58552014c28041a380be2af20cfc2411fc60e6a0ccc12f1461065e6088355173d052e1068b18824317a454a40e78242039c0a585e51386457a090c19701cf052c073865b2185039e09089f3033214bc0a584cf0bd2067c2f489e100ee293c103805d024e039c18283c51d4d067e8a5874e824304848768213152d04862f181990296133c6f883c5229604820ccc14b178e236c2f1915f0cb22f020cbcc0d09b627ea0a5c19911b6065c0a5801f062645cc3fa87d10cae2f1c68a84310f4625ca0ccc1970296007c267892f02460664697862e8333133c0a588d1078a24bc091867b104e06647c18c128333196c745414b8a32067c0ae8199034619bc3fa87c3099e144c0a587f283472ff426d89ea833f2fe426d89e8833314644e2419786f6133c0cb892f11a2048c1e289f31f062e520cbc51f032e136c28c8bf6832f14644f3418d8a5e23ec7ed84e908b612341d6418b925e296a0c3c0e506d9039e07384b482ef162c2f48fc8820b3e9c3b4867d05ae081c38f923f054103d60968376802f005c07a8523131503d64c980170cf626641978994802f005c07a898b1332134c4c640f5932617a44cc80f5148a04144cd40f5933203d44c940179332264c2f4903b13361da41038077002e19d41f0898b0b1e25720b7c2830bd61b8a0afc349035904ee31f813a82b33f541e1413181ba04c20a9c6531135054628b8b748297178c0a5414f8d1626ca0a0c5570c2504ee31b81c4826b14a463c413386920cda098c0df06f9047609385210319046e26f90d107923cca08cc0410432091208bc76f202d04562c884628227480c5be40c78b22031a088c5e50b9503561b8871880e70cc402f4063840e01da00fc01f0bce181c00f88550aa2132c30b401f803e035400285510a5219e408081110382045403981130c8218cc284894f12be)) (q (ReplayFast.packedGroup 6 0x1a4c02f85ef0c0e18fc2eb895f081a19ac13f85bf013a0404004804501220cd409684d500021b0c2d785351db6415c05c404580e6008c23b8b530bde181c31f85d712be19ac13f85bf0b6e0024319804501220cd40968f6f1da634dc21b8e9a808b15a433a86931eae3df47bf8447057a1804393878d08e203b40748e53008a3a8a04ec023003e23bc080866b16ce303c1f98ac280e70284335804f00e62e1404e8213153101ce01186750c662584335804f003e040403988ef001243f43a290ad01450286335804f020201cc011801f11de1f741d3809d8cd6013c011801f23aa00245b385b50121013e00680048013008c00f866b001204044778b5b17d20fcc55a40098012008c335800d000a021c29886330396107400f86550d261a7402f402d8fee4792004c66b001a0014011801f0c66297c5ab87a12346081c20e8009039601da011c023009e0034016866b04ca00ec5ab80050c7e0272016c66b009e00ec011837b005a003423f866b21422d845cf80af21ed00b61bd8023009e19ac01d80a10caa029433887f5203a00b417f80af840e01dc335800d000a18fc13f824d0bde195433887f50c6624c41a48ffd16f61ae2052c66b001a46f4335800d000a18cc80e8795094a04bc5d48a370a5a072c3ab82fe81431204335800d000a195431f86710fea1e548b784a3014202bc2f780a4815f2e7c29b878f1f090296335863f0c0e175c2068f85209e2d82050c00d000a2ddc5d9809d84fe09347fe40738b161644625404f86f6013c5f48c0f1876068c03987dd0d061da2039ca6b181e11fc61d866b0c6617cc1dd8931184e14dc6138adf170a255c0808fa31896080445e8072809f013c55a8ac300460226080858b00dd013e08085e908ad008e33580230076251a011ca910046147457340239876012c603847f0cd62df408083f315b1007600e800d046a0314100804f016e008c3418001068e02bc089404f8bde1c6c11a8d1d044d008e05e8caa803b0e3c1ca819f1955003600681d105e200341a3804f013a02842f8808906d6042c31f830f0d4a175c00e8231109a11541758023014a1404340410b83f2003405085f1013a02240988da703d1028604e80a103f20034027810b02f60dac09881d71a3a20ec6c986c682f72d9449c410b81ce195416d87d8813b0284027809d1116027400681f9068e0642069c5f908ce187a044c1f9066a00341a3839b011201d204ec1f9001a075c069809d1075034e00681d701a6172465840a183b6003612c8077009e00346c988bc801b02840068aef00c6082a050c1c500ed02261a283910732364c05e87bc809f013c04480a10026042c35181fb00ed042e02780a11b62042c0bd84cf01ce23441fc8b5282f70284802800d15de004c00f8595200a0034044801f2276013c802800d15de19b43fe8711014236c408585350ae211ac63086288143022400f8077040e0bc401a800d15de251c3ec408983ae02241a3827b009e156c2ac883b01c226d46484089868e09ec085804f8112013c0eb80a10d7620ec42186350c8226dc30840a18836028418f404f81121e4c044863f00ee013c30382dd04fe0dac5668d20811308f4006801f011205ac116828906f601dc10387a1170628c425390a516ad0226044823d001a007c0bd86330caa039c14880772276081c1478c9c852314b4355417b847a003400f85f90bf60d340bd860d0d761b020bdc077227605ec103828f8f4217945c1417b8cfa1c7c19f408984b208f40068089051205ec57784b304b20a240b5863501ce0d3430c866c851314b428586a10a1a124c2308420850b199432240d5913e035431442838f8a199c139c02120ee0752138c2cd20aa1852134cc0b0202326455f4265953a2e5c109848b1731083e5cb8afb0bd62e641078a9c822b2c7408a8b3e84c326d433580e10702237c91a425ba2aa045a105c0e70fb1045e8fa8117041619ca08bc1170cde196432d867322e6039c11a8c16822f096c33786550ce6039c655834d0e36196432d8925157e270c2cf8b5304261d9c08b425b8ce645cc472420b8cd6400407386070bde1c6c655820b1042202a12cc21d00ed022e045840e828f022c0a3400f8116003a122c08b20d9051604581448483022c243423b81161bc2114c08b0e51088e0459048843f022c853419b8116412a0c9c4670d52004205dc2f302ea17cc2e8405f82aa00b40c98c270336017c1bd8c2102022f6c2c58bff11de1994268890080bf017c0ed8b0d0175017e567810100be04941d08b2883371c6c613819b08ee16945a980fd0416017a0cdcc210a3a2b3a02fc20100bd064e0aa802d1862309c0808acf0bc6115a0aec6ed218e2b3a02fc101159e0cc402f8b7281772ffc5ed90f3012100b60ae819b005a02ec0068235006a3a940c98a7f213e2c9a05dc92b005a01dc05d8077040e1bd490a8c24805b00b40fcc1c500e900b633a800d16da27a45648c1f1f4a2fe43fa802d203a2f5c8ba83e11645066e0ed8077033600340e2c0350439066e1038a5517f2066c5eb84d30589066e33a86530a5e07e20aec21f1752066c0ae8477125607140028c25136a17948af8a5f13aa13a433141c588ee05743038b5318460b5c564830d20323fc45b6419b843e2ea4111820700ee307c28f8229184619642f78607125619bc8af87f50ffe) (q (ReplayFast.packedGroup 6 0x6e4066880c81a71a1c31c831719a6142c069413d801e00cc03380f508ee014432983f9152202bc6d482491a9226946b740f587f237d205ec3ed001d01f6075807c8067003c019800f0ca60c6c6e94067801e194c019831b191900ce3298477017d003e028814b1ece019403381750d0e18cc31c800f1b6e374c2c38e111c32343489c8335063211144648de70bf235f428581bb0562060435a82490279003e028814b1ece0194033865309d615a40198cf719e634246878339088a0e3c2388cfb0f1a0ac400740338ca613ac02886850c52109c8c49185060e00cc7f0818300e2005c0bd80f503b60ce483c80bd000105ee0288cc719a20464665414b80a2019c0ba865318e632246478c5f191a05ec22283f1190201ac27588c918ee15a4631913908e206d463d878d056208a2044c0511b6601be2148dae80cf05d402886850c5217d404482071b2608747f0822b044a09b4899806700de052c0c7819f0c0e06620cfcc0f0ca62f4410380511f9e2944097823718b6334466583cb079d066602886850c52182431b85470c6618ec344863903b20604676825502e209c48f8418f981e1a1c31c8c190f8e1034284922e8297194c011814b241e30420a5c5e9220209a2037c17500a2194c7098c8f1b7238046c08249031e2af45618aab0b621132033c0510d0a18a4044822b22660874136822502ea17d432980671c26323c6dc8e011b0209240c7814b0b5606640378ab48297194c011865b0cda1fd43e18819156e0b8c570406780ce06e426280511bf636ac6408d7102f611141578249044502260ba80510d0a18a42fa86890ca6052c04480711ae61af4150819f0fba008c0548f2f098a36ac1258c80833f35642628d4a8113194c0cc819f01122ad20cfc0510d0a18a42fa81990ca6008c2a2866d0ff61bdc0cf8ab1156e162c79784c50b65067e32980230a8a0a9c0ccc65315be2abc4e1866d0fea252400b414b82ea194c0a58abd15862aac01185450899052e028806702ea1a14314868900e235cc35e82a103220ff40a58c671aa6356469e8d391a9635247b381b9088a1e5c870863083230144453417b80a23d9c0778c7282eb1a1c267858702cb194c05f415183322d5a0a0c0230f4208cc8fa901f1dd904f6752822280e304f40388c67049234d2038c24b00e104f60288c731a7a091c6b1411380a21a2434281f5022504c602882031952327c1378ca4823f03fc0ba40fd8376113c06685d2801731fc6408c67001631aa026c0fd18fe01346334113907e0872085c0610ca631ba081c3c9156903f602180411a9103b62148c7e81d3251c57340af8ca62a447418213128e303a028c05101d20e6405740e981fa240c0ef40bd80820fc420183fd0afa02f46e38dcf1b8a375c26280ed073e33dc120810323090146074810b03120ce486a861d1bb6047c656880f20f2044c6e983f10806371c6e780ed12ee000416180511ff5044e32981130122005c10988da823f0ce4329811f1ba6044c04880170e7e236c1068f70823f100c1fe86df1b9d044e34386890d0a058c0b28cf7231206f2074c653073203a2085c6530802102420382df02160e643018dd282170ce423a40f7866a02ba074c1db0c061b92069c18100761ad2066c7810475026e10e809a815f1a1c34486530d0a04f405740bd88060ff41f88dc71b9e07fc6e240b98fba331a057c083037902964c286b8814719ec22b407fa496267a036c2150ee1008e011806d0146013c08b87f506f6441a036c0a3009e045c3fa806d00460dec052807f0146039c485407f801a028c011800900960994073807e8147003400480af014609945f28659195e20c2051c00d004602bc03680a3017228c45338a370d96286a05cc505025e432461b40af80da021a052c81d14d1028e08b87f5203a01b4039c06305fd01b6039804f001a00243038cab0bf6212c165806d001a008c039803b009e00243038cab10960b2c577866f0ffa1c443fa901d0bf6073c6788b5308d63ca429a837b0a5a251c0e5857119b901ce00480730146029465583710bde1c6c30389b5076a038407f80d4814b01cc0048cab069a26d408b87f50e8e003491f83bc8147045c3fa802306f61ae401180730012181c2fd81170ffa1c441bd841d0a6a1ba426e857280e7045c3fe87110fea45bc011837b01ce01cc1b890b10a6a156c0528571013a1ae421685e517ce0544612407380e60d241d1800d004617cc4da8009005204cc06680d307020d3416b80a2814b048435c40a386f6045c3fa87ff0e42028c073825b070e084c55140a38d720e0c050c5e51771027607b811680e7008c1bd811711da1fd2011c0230012027408b87f500e626d4004900106920e8c0ec409da002007c006804f0c0e32ac2f785fb0bb6155c369831080e7007c03988f112f61ae2039c9b5001240040ec802380ee0874011804580ee00a6103825a8047007c004804f1956400438d86070bf6155c0a0806d0196208a004c0290012008c00f866b0d260114269805f04d2145c039811f09a62c645b085ed234501ce0148009008a134c03980230cd618cc8f98087149630245b04045805201cc01186550c6601148f98077040e1f62022c0290012195429191a7190e3272014c0730bde18fc30385d70046007c319847716a601146bf802905b901160398023003e) (ReplayFast.packedGroup 6 0x3e2c618400381de15d2000c003080e000402886850c51000600186890d0a0004029821d044207dc07d400180061024003800f0016000432987231dce02fa007c00b0006014434486851aae1f7416f82a8800f000c8bc868500a21a2400382a90172002e000800301f201443448685034e0bc419c400785be000a000c0010006194c20480bf1ba5000630d80030812000c34388590b0e03e423380071b16003c6e3800b00f20002007c3f50005002e00180f900a236846e780ef0ad2110c23887910e861efc2118d40800718cc0058003001e186c30f400f80ca002a001c00f001611dc067847908b2000c02886870c6e18cc34486530d0a18e40e78011124a2144411855f02b2008c28790bd006e0cc441f809a80171a1c31c80030016143c00780510d0a18a4233804d0066194c0e18fbf075a15f430786a9081600c40ec8879007d002e00780510d0a18a42338003009a00cc32980990016005430786a90ab6007c07080e3103e02fc2758e11191a35f46db8dff1bce32f46968249055e110c0d9863c802b026402886850c52003c01e81cf002a064c0b48740807b00f400780510d0a18a423382e8807b01443428629006601340058099001e119c3298553007a032c2be81d903ba102c01fc0f701a2466201ec00f0016154c02886850c5200cc04c8467000618e40b8813506c6102a005c099001e0144342862908ce18cc026863b0016011c2ae85a901b60734400832d03b203da005c40d001e0144342862908ce17d402686890ca6008c5a9903d04562e2403882a115be2ba43ee87c68007003c001850708be072402886850a9602d423b8b532231000e019800b0006102c007857d05e9000e001800f039218cc22c847908ee186c234861f18b1002e3298f5b009a01c41e28003049a003c02886530d0a0fe431485f508ce002c01f8023197d002e028868507f218a42fa800b009a01c4019800f0a6a00f46d58d711a960abc020890704da019a01ec05107f22d4c2db800f0392000c3428629000e002c7b38043009a01c40078057007a0e9402d403d807a010464f405b889202043678725008e13b420c4057809a01c40288daf1aea353c65b82af008209dc483400b8006003c0e480950c6e1a14642800b0bae05c423c8c89085e10a462b8c7f0087016c25f400b809a093400780510ca61a1400583c507f218a42fa8467197e008c01f8f5b00e100fe574853b15bd002e019804d190a31fc01f80710016324c30d8429191100fe849843318ad000e02b85f50006321401f861b021603b4644403f801e14d402886890d0a319c15080668007010c0018095001e11e40a482ab015a0fdc23b81c9009a014434486530d0a042c41f8071007e43040988907150229ec54484dd1b6d000e02186890c6e003c34285dd00ae00542fa853500a2042c150800300ce34f2001c00f039200fc001806e807f00fc01e8041193e06746634003855e01443448685054201340388f6702d6003c29a865301021b3c84080670282000a037c04d00e235ac6af82b11a6a010413789068087013400780570bea0724028804301123d9c037808b00fa35ba045c00f0a6a092415783cf098e09b436b821d0e860b9c1bf806720f101be0288db300de36a2044c00f0392015c04a847908ee172462c4043807e010c01e8cdb033a32ca02bc00f03920254019804d00a2194c342862907f211e40a482d500ae008c1a0836b1b2244a4198804301363684000826d079d015e02886850c5211dc62c800e809b194c026847706f6014431b86330d121a1402b80890046090c2df8101004207d413f82a10f1604c45888b3516160f2408a4089809a019623b800f08b20ba202bc04d08ee11e400780510c6e18cc344868500ca35cc2ec81130542033c04480db039e187c02b408984c2316202bc04d08ee003c22c86870c7242a401b90bd00ad019630d804d8066003c29a80510d12194c3428629044a17d40c1894d1ae60a84010803703d6019c6338d531a7a352c69d8d391a82019422182ad06320c546748d45036e1e5c870912f07a201346a490cf0c620e7c0a340678ca60222019c00f0a6a014434486530d0a019c1f686290bea00cc1128d7318ce0a84044c7dd00460222019c03300ce43541c78c768067003c0e180510d0a0fb431486330c76022c019832c8117019c0288689143a44a2033c3ed00cd022640c80a880fb35d42148d7880cf01441f383f10d0a18a4033865322661af44af822b00e2022c54880511ece013403880810db21b740458569015e01f40e98df280fb01447b3807101021b3c8408089085235e46a98d09055e0f3c7e1811902c601f41368f150fb902be6828163002d022e6fa8e1108523822033c00f00a21a140e683ed0c5200ce1959132801f003c329831b001e11dc03380510c66194c05e80330bf2022c07480cd07f22a4405780d301d636a46d28dab1b7a0f2425b869917a503ae03280eb049203d46b88d6f1ad60ac407e40f580a235cc08981791a92351407e8d4a81a701446dc8d59049236046b98112819b186c007408b801e186c70c80bd1bfe113c0198de7037601446db82b100ce03ac032800f1c36022c07a85af008635f40a28d7302260642019c633017a003c23b803300ce0194028813d0c3617ec0b28e191b6e37fc70d845301d60acc0698d0d098a)))) (q (q (ReplayFast.packedGroup 6 0x17bc33b80b301721f0c01186070cd626d4045848d040a01944af827f0b12165c03d83c51221027e0598117017202f4160809f010349344c28081065e2cf205ec01f011502064c280810d71027e04f80b8816702e438b803b01660b044e391f50ffe1c841c2809e81731fd440b81170e2e00ec23b85310166467405a80b9099e161c8658535140a298434f40b9822e475a05ac5310cee17bc02b8477028613a447d8859034224bc7e287a70c9616a42eb40b38046007c52982c9014f23ec22f88a31bf9027e2f48ea511c6083c1978b02813b00ec752809d15fd00e629980e50072024c47e81868103148c589406b800e00b6016811680d3007c091806b0046013c08b824f0fea0f143e1901d0e8e0bfc0408b2b18723ba40b58068810308541298b2c80d7310459791c5002501a6060824e80a345043f7401d803a19fc1a382f305520b7c00e867f068e0bcc1508cc90552029c136856d04a2152403482af18d219e433b837f071e12fc01284f5223246bc8908d55087e066a00ec25704a20dfc1c784f1004a0e6420685c100d619e433b826d0ada0ac48909119235e10fc0b6821e8033081c03a80130426040a009c01d0026006406b401394d6004c5f4812f0a4a0144803401380322eec04f80070026020459a409f94d60244093805116a102065358091024e0c047fa80b280a3034c00ec091003a00645dd80ef068a024461d80f5000e36ec5f4853300a201bc4414051812230ec00c8bbb01ea001c0678c0e803b03ac5354019803202e41bf8c4f1466303c2a086610f0d006660780510cd6024400c8a6b024e00745dd8081187628f434d408181220064535812701010146048801914d6049c0288081803e034c5a880068033027c00381890d26020400c80ed0169006604f80070102303c2418b35012200745dd8957017a312c00c8b850f62132a05ec683013e001c00e8bbb011614643828b84810330ec0718091013e001c61d8dbb17c62fa2039c4af125e11f432080cd000d00760398235170a007459a8adf0fb6087460791750e8a1d442f786070cd20404100822f20061dd4792834d195618fc2eb895f1e3e13042d390fc80e700748c08997010201cc5354081803a0382039cb3515be1f6c8ba874b09120a0200ec01d006a2e1403989571896303c0808591017a2fa4004828501021d1446640bd981e14ac2978007187614dc05e4081885609342a183930102097423e87390eb60cf41a6861f0bf203cc0d840bda2b2312a05cc37f146602f404fc1890172032c071809e8197036c07a80cb1775036e07a80db177503d607a837f01ad03d60778189017103be0718c3a81db29ac1dd852f17c6303c24184ed0a823e8c0378c4a81a727f453580d30e56001a069c0d30ad227f453581270bc219e404f8301203a1db490f8bbb02a61a0a069c9fd0cf6034c5f440eb824e0c043a687110e121bfc61d872b023a001c0b58c3b181e28bc26c8763045902d605a80d783b62eea05acc4f17d215a404f80070a2e00241bf80eb01ae02d462740eb8cea01c459a8d6100fa312a071c6830a3e1f6c3b440e1966a255c60781d113fa075c2e49005170a19a40a681010eea2b7a06dc35518761e0c60740d78d06148c5dd834f170a19ac1a6861f0bea32ac62589970b5a0402069d0f3181d03461a3806e819f136411c40cd8bf2187c08085350bea16e202dc5f30af2016c2c080551961032e56f837f169a346459a867900e202f653584c313f902e61dd80798be601e2029c28b050e014a05ac67500e102be10a816e815b2a7c5cf821304d20a345d24001800247ca04dc0010b3102660008302812b000417d408b80021042044c001190502060008b4e80fb00041844079800224c2039c0010d55009e000802680e300044b0406f800205ca033c001082901960008d8c80c700041db405f80023eb202dc0010b05015e000869080a700047bc4051970a30ec607816714d50136561803b1579011e26c90a2808721ec2ec810f067204ea020c0d7000d00fe4248cfe807b2e1c05487a0806f1e845bb40338f422d5a015c001068e0bcc2f988e71262001a007c2151c7d002e1aa8104800f017c0058033000e2db46118e511591001e000800b005600cc0028677000e00ec4b0800f1d4a002a019c033001600ac9278ba8806700dc00581170fea1f0c12983c50bc616343f98657127e493c0194037801600ac01b803d249e2bf201ec00b022e478c015924d175100de01b924f001500de0008037000e14cc1a4802b02e62eb201bc00b249e0004003800b00562ea45d682650cee25840958ba6806700ac00589bd04360992015c00b001a00ac0aa400b984e0424613800b099100c61e281428017002c8ea800700622f8c0aa4031984e00c43a2810905fd00c6613800b23aa001c0af893722b613a41b68093186216345ff86610d6211f46fe83c502123442005d15b184e001c594821500be0bfc80e876d159e467c0ed8bae800f002c00380908017011400540158fea40740394007800e005403b8207001629547078116802b021c003c05f000e2ebc3808a5a800f001c03b8207001a458c0aa401180c6458a007cee314fd001e567800f184e00440038c2714b6024409381ad17b5004661380910bd2041a007cc2702022ca42f5821505fe05743a5400b810e04a45b6400795ae) (q (ReplayFast.packedGroup 6 0x2ec128811f00c60a9200ec0570be60bcc45a8cb108e611e419a85b7068a367417985f3200a07c4048801d0f8a1fa4139826a803b027c009858d0b6e0d1417985f3007601e400e8063000e026471d824d012e17dc045811b006d025e00985c7003214ea02bc0b303820e3c2f982f30b6e17d400983451b3a02e42e481a704a2015c02d817d00c638ec2a1824d012d02e61a281dd03ae03cc2e881d518d902ce2db80b70166391c01a8334816702dc2f982f30b6e0d1405980df01ba4154755805700b607841a2805700c638ec0ea826a81670d146ce82f30be602cc03c801d03e6018c04c82cd1c7502ce1a282828157084c0224051800e19e4038400180020142009c001002501ce00080728123000404840a58002071a050c0010315027e0008100813b00043ee409380021d82047c0011619023600088ee811700044c4408980021f3a043c0010d05021600083ba810300045cd407b80022d0a03bc001227901d6000892280d700044b8406580022ed202ec001143d013e0008a62809b0004515404580022bb2021c001162101060008b2e807f0004583403d80022f1201cc001183900de0008c44806700045fa402d800228ea015c001163900a60008ac280470004554402180022a6200bc001156900560008ae903fa004c04780118002220a006c48d000d00162f8825f0c16176a000c011002a0d2400285f1000236741798089012620fc12f81d703a20efa000c021000e008c000802b0a7200b40c28657001a005c8fa906522be20643fa87fb0fe60afc80e879d00662edc46e91631a5e0d84923808d041200a40cb403386aa4192000c01500220004002402b805a493c5d94023800a0054010802d001a004433b8c49219601c43fe8c3d0e221ad40038519001a00b44ad8007002a0044002802317d600e44018c10804713744a24021805a00340088015000a19dc0388021189230f489b8bbd21961fd43ff901d0e420bfc1038c11004614d409f4023a4920362010c65700220054002867700e200b400b924f176e23745d990cb0a3e458c697808d0ff61fcc8af821104121e74010835f06c2008c05680298a3e135c48c8feb085a10d42378245090a164c1ea83ae804714f405640219b2e02b200ac015001a00b401e8021002e00b4011802906ba34641788bb6805300845f88016804700540559162804300540068017005a2cdc64b8b30802b003408b87f5002a0bc4010901d0082005a010c02d146a029200ac0110a66001406880050022003408b87ff0e421fd480e8017016a337428f86b9190e0204015400d80220014006802300520054010866b0a6619dc2f78607136a1e4c10285030c5a01940214021802a19ac0148011004614cc0028021026e17bc30389b50f2618b4131832504090056011800d005200442998005059218b40919021002900a60088be30045005608b89f70cdd00460228015000a00440068129005a2d2c5b08a3117022ddc86587fd0ffe1c4439083c6802b00440118259000a007c29784e900ee01740174011805a0114008812916c1004601680451386004403b8207002a134c019401580ee081c01690f702a2419a008c0450022001412c85f10cee00b40a98077040e005426b8036802b00b40228015007d0046022802d02522d2c5c3924d005a432c5c04005809a001400880e7005a304432d866d0fea29b47de8c4c80230044002c02903b600b40268005009e01ac0d7924f0141013e014867900e2001408b87f5203a013400b802d05e200ac0278041a49e00ae0168a2c800b00a40ed8004805300ac014804d00ea001408b851f0fea00b4020881d1771010608b87f50d72493c0d7402b805201340168c3d22e61fd43f987471f2201d40158bb300f60dea015c04d005a30f432b812122bd00a60268041005200b4002803b01d2001401d837b005a00fc3f98f91042e06bc0158120810300b40408c3d233e2caa040c02d05761e7c59b404180820bc40024041822e1fd480e804119b9013e626827d166d0136011804f022e1fd480e804d01022f8c66e802301022f8c02781170fee007c0038b3323c90206022804e809b008c026804f17c60112026c04f022e1fd4020cb330751005e016801700462b840208aaf09ba483c10380811091005e0168041002e01345708b5517c62592026c02d009a1fd480e82ff040e02063f98f91008201d455e82b5154901360208569022e0adc02640418082005e02280168083005c016804101022a940168117010a000492680bd15c102160168add022e1fdc2f291e5000e007c9278ae08103076c020c02d15a5005e00b8075040e00b43d08a92802f00b45528a93002e086455e403b803a0f82016c02d00821c5c01d8001010d01060428081022e1fdc0204081805a01dc03cc34900f100b6178802c80f748ec703816b0a6a13bc034c22d000d00b604380b90166045c3f9807b00d200b40458081013a178c9268b40813b00b405c8069011601ec35c80b3022e1fcc040901d0f86493c1808b41162612841294081864e2c2458282650d72195c24d402d80f602e480e87c31666022c040802d078a001c842824e81170b0405c402d80f62ccc01680b28103094c59c406980f602cc08b87f701724074599894323ca001c034830080f7020438d807a8103027c752809d0166045c04080b880f7) (ReplayFast.packedGroup 6 0xe0008003002617a400480268007000c01a8090800700040088003006e004c2f48519200e1da409180251fb60d24323892c806b00040088003006e13a400985e900ae401c04f80a30089000e0028001002617a401c806b0a3e250c33e876d0f721c7401a835306a20e2404884d90aea000c2368df91082088a01ac0130bd2147c019c785000900b628f8040804300d41f0401f801200144608012800b005400f802d00120014009401f802a007c0088033006201c423b88fb0be6008401a4033802a02b4000803d00ca14f428f80130bd219844cf86cd0e3a0bfc1098092803f004c00a803f003e019428f8840803f00540198013007e085400980110062007c0254033802600540048841007d00be1aa80388017146400540058bd20014803402781561da2012c0010151006600c80091082004a00cc087002a00fc3e6804c802b027c00a8019013a004c2c580110032021c33b85ef07ae00247e48012802b0064599809d0026005400c8001013e162c2d087c10dd600940888053018d00963e5871d002200ec00690290c59005e020853d00550046008801b0032005c1bd802f004a04b40484025802e0dec00d9006802f004c00b80110a62034400a8019013a009c17e40178022006404e802700360162008c0110002006c0248033002e010c0128054802f000402480330022020400b40498036012400980011bf20114008801b00a1015600480c280a3492c404401184ca148c00d867d0e3a004c00882fe80931c744044025800200cc1aa801b02b60dec28c8050802f346400b4021809200940e78020805f00bc3b440538bee01ea025cd110029001e0068069000e32540259182804f076c01380828093117c029402f8086083400b402782460244013887709d23f6c47d849123220122013c4770122006400081230a5e21dc2748fdb005e23ec42c83950c82191c325800d0a0601bc0138055002a100406f82671866170c0b08ce280b300245a34057801a0282014c2130025008e01185e9000201140148093240200d4038800900fd0156276856680a713b488c40078a1e001a025c54f000d00ee2958006806b19e40034031800202d2017c001031900860008740803f0004018401d86aa130c048400980ee023c00f8089091a050c7ed83c50246149c0098009013e02bc026400980ee023c33c80890a4e0072000c009010e002404f80010026162c04e8cbb1f921f2c28f871d19b90026004800117c6004c010802f00950086009851b013d002600480350042004c04e809f166643ba01ac021136a19ac2f78607046a1e4c102834b00de13fc03e402180420022017c51d002d008601a800103c5002600985e9005e02740048213003200843828022805f004c2f490ef013d0026000867506f60f8403b4005824e0242000c01f00020024800802f0bde181c002810d1956176c00c8066805f007c0038015082600040468519001200ec2fd853509ee1eac39780130f3200bc710403b803e001c00a80010bea104c00985c50fa61cbc7108279005f084c00b4001803e001c00986750a5e00042fa860f0c1a181c04f80150b1623ec27485350d521a8c37e823f00e611f403a809b11fa076409c40018a5e004c00f80070a3200042f785f3002a163447d85351f4611f4241857b0055000600080150e3616940024001805e0064000402f803e001c20985b7005e027c33586410cea0e3400f847711f622d46fe91af043a253404e839707ce0ce44638f20805f187c5a488b4800300bc000861e805f19ac04f847711f62bc445a8555129a0cc40528718800b00ec002802f09d2002201dc01f0076002403e403b803e01f42f7801f0c0e043431f80a70bad00be00f85ef0c0e0434002863f001209fc2eb852f192a014c9154005803e0494425900100090076042892c803717a400940118426008a000c1c100020bb400c906b00bd00060008019067100062f9801903820074017801b069a004c008803b113207b40f2898f00ee0de407980f901aa19d45a986a50bea1aa400a858d00aa05fc1168007213a081c14f9043122e093400085bb0051015624880948077004400c801b17c6485a008c01b0032485c00985f30032070400e802f00362d4c1b78629002a0044306803b040e04cc0f1403b8b1a06a2017c37506e6183c314401d8036070400c80ff03cd006e00c801b08ee07042f987410be618a4354840900a9006e00c825100e2006c23d8812803717cc00c81c10e8218a400f8b5305a6183435480b1103e446462a88928033007400a801b005e097c02c81d1003a005400d802f04be016406e834500de004c17985f300c202dc42981c3037e00643148933066a175478d8511000e024428984cd0e56017200cc0570a860d1400e801500de006c017825f00b2018405b81bf0cee016c63e809f05e617cc49983351e3606ac289861b0806053c01d8083017e00647704061803a0054017801b04be016406e8345017501666ce83be80af007400a834500de144c103809f007705dc009402f8036007400a834505e617cc3c482a300b21f1403c802e8037006c1a285f313b207ba00dc0f30a86075c39d801d002a17cc179834500de032401d8479018a18a407985431fc20a5413880610122055c00d403b81e2069200ec057003a32c4203847908e60d1417985f3016e))) (q (ReplayFast.packedGroup 2 0x540038017001219f438e800f1fb6048c01180290609003e00b80050006003c00e804e801f005c004800f0121005e0088021000d003e0018005000200cc023802e800f00440018019000e003c3468041005a005c13a4007801a00ec2748fdb00620654003400f800a000c00780128033001400183550031) (q (ReplayFast.packedGroup 1 0x1c009806d00550006005801f00260054000800b0036002435b86ed013e431c049400b8692006c0038005000617cc0054007802617a4008800d0026) (ReplayFast.packedGroup 0 0x385190006001c000801b12ce0012000c0010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37768 : (runProg 6 (evenMask 217) (s37768,get4 s37768 0) p37768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R Z4894 u76 76) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5795 u107 107),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2849 u56 56),Z6642,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4155 u84 84) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1101 u30 30),(R Z5066 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6900,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4576,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5241 u114 114),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨Z3428,(R Z7253 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z647,(R (R Z4745 u76 76) u114 114),Z647,Z647⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5494 u114 114) u115 115),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u80 Z2493 80),Z6438,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3651,Z7824,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4920 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1920 u102 102),(R Z5821 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6708,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4224,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1124,(R Z5119 u84 84),Z1124,Z1124⟩,⟨Z2154,Z6048,Z2154,Z2154⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7000 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4615 u107 107) u124 124),Z436,Z436⟩,⟨Z1386,Z5285,Z1386,Z1386⟩,⟨(R u62 Z2364 62),(R Z6256 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z690 80),(R Z4777 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1666 1),(R (R Z5620 u107 107) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6494 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4024 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z968 u84 84) u115 115),Z5014,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1981 7),(R Z5848 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6803,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4338,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,Z6100,Z2204,Z2204⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R Z491 u90 90),(R Z4652 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5309,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2413,(R Z6362 u28 28),Z2413,Z2413⟩,⟨Z3547,Z7549,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4832 u76 76) u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5646 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,(R Z6534 u28 28),Z2732,Z2732⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z5038,Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6880,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4450 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R (R Z5182 u84 84) u114 114),Z1203,Z1203⟩,⟨Z2258,Z6152,Z2258,Z2258⟩,⟨Z3376,Z7148,Z3376,Z3376⟩⟩,⟨⟨Z550,(R (R Z4703 u115 115) u124 124),Z550,Z550⟩,⟨(R u29 Z1569 29),(R (R Z5475 u107 107) u114 114),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2450 u107 107),Z6404,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4872 u76 76) u107 107),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5772 u124 124),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2772,Z6576,Z2772,Z2772⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z866 26),(R Z4900 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5801 u107 107),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u120 Z2854 120),Z6658,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z194,(R (R Z4168 u84 84) u114 114),Z194,Z194⟩,⟨Z1105,(R (R Z5071 u84 84) u124 124),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z6912,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4586,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,Z5246,Z1358,Z1358⟩,⟨Z2342,Z6214,Z2342,Z2342⟩,⟨Z3441,Z7267,Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R Z4753 u76 76) u84 84),Z652,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5499 u115 115),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3967 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z4931 u114 114),Z921,Z921⟩,⟨(R u38 Z1925 38),(R Z5827 u114 114),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6726,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z294,(R Z4234 u115 115),Z294,Z294⟩,⟨Z1128,(R (R Z5125 u84 84) u124 124),Z1128,Z1128⟩,⟨(R Z2162 u58 58),Z6058,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3257,Z7027,Z3257,Z3257⟩⟩,⟨⟨Z453,Z4624,Z453,Z453⟩,⟨Z1391,(R Z5290 u124 124),Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6272,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7502 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z4800 u76 76),Z695,Z695⟩,⟨(R u1 Z1675 1),(R Z5626 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2626,Z6502,Z2626,Z2626⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4031 u76 76) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,Z5020,Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z5856 u114 114) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z6839 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4348 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5166 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z6116,Z2210,Z2210⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨Z499,(R Z4666 u124 124),Z499,Z499⟩,⟨(R u126 Z1546 126),Z5436,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2423,Z6370,Z2423,Z2423⟩,⟨Z3566,(R Z7589 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4859 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1729 38),(R Z5754 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2743 u61 61),(R Z6544 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4103 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5043 u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2024,Z5976,Z2024,Z2024⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4463 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u56 56),(R (R Z5188 u84 84) u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u100 Z2279 100),Z6178,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3384,Z7167,Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4714 u124 124),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1586,(R Z5480 u107 107),Z1586,Z1586⟩,⟨Z2454,(R Z6412 u28 28),Z2454,Z2454⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4877 u76 76) u114 114),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1848 100),(R (R Z5777 u114 114) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6588,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z878 26),(R Z4908 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u38 Z1876 38),(R (R Z5806 u107 107) u114 114),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2865,Z6674,Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5095 u84 84),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6946,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5275 u124 124),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2347,Z6224,Z2347,Z2347⟩,⟨Z3447,Z7287,Z3447,Z3447⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4761 u76 76) u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1640 80),Z5505,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6462,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R Z4960 u114 114),Z935,Z935⟩,⟨(R u38 Z1929 38),(R Z5833 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6738 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4247 u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5152 u84 84) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z6068,Z2186,Z2186⟩,⟨(R Z3261 u128 128),Z7047,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z460 26),Z4636,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5298 u114 114) u115 115),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u126 Z2390 126),Z6284,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z7513,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4807 u76 76) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5631,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,Z6512,Z2633,Z2633⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R (R Z5027 u107 107) u124 124),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R Z5864 u115 115) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R Z6845 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4356,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5171 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z6126,Z2243,Z2243⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩,⟨⟨Z515,(R (R Z4675 u114 114) u115 115),Z515,Z515⟩,⟨(R u29 Z1555 29),Z5442,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2430,Z6380,Z2430,Z2430⟩,⟨Z3572,(R Z7593 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4863 u76 76) u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5759 u107 107) u124 124),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2757,(R Z6552 u28 28),Z2757,Z2757⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4122 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5049 u115 115) u124 124),Z1079,Z1079⟩,⟨(R (R Z2055 u36 36) u56 56),Z5984,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4560,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5214,Z1222,Z1222⟩,⟨Z2304,Z6188,Z2304,Z2304⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z612,(R Z4729 u124 124),Z612,Z612⟩,⟨Z1598,Z5484,Z1598,Z1598⟩,⟨(R Z2475 u64 64),Z6422,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3619,(R Z7750 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4884 u76 76) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5784 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2807 126),Z6606,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z4914 u84 84),Z887,Z887⟩,⟨Z1897,(R (R Z5812 u107 107) u124 124),Z1897,Z1897⟩,⟨(R u120 Z2908 120),Z6690,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4186 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5100 u84 84) u124 124),Z1118,Z1118⟩,⟨Z2140,Z6032,Z2140,Z2140⟩,⟨Z3231,(R Z6993 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4602 u107 107) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5279 u107 107) u114 114),Z1375,Z1375⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6244,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3454,(R Z7322 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1649 80),(R Z5612 u115 115),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6476,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z4987,Z943,Z943⟩,⟨(R u38 Z1939 38),(R Z5839 u114 114),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2952 121),Z6758,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4330,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3320,Z7084,Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4645,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5303 u115 115),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,⟨Z3531,(R Z7525 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R Z4828 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5639 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2722,Z6522,Z2722,Z2722⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1041 29),Z5032,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2012 71),Z5956,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6866,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4430,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R (R Z5176 u84 84) u124 124),Z1183,Z1183⟩,⟨Z2249,Z6136,Z2249,Z2249⟩,⟨Z3359,(R Z7134 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4690 u114 114),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1560,Z5469,Z1560,Z1560⟩,⟨Z2441,Z6390,Z2441,Z2441⟩,⟨Z3591,Z7615,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4868 u76 76) u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1787 u36 36),(R Z5763 u115 115),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2767,(R Z6560 u28 28),Z2767,Z2767⟩,Z3818⟩⟩,⟨⟨⟨Z155,(R Z4138 u84 84),Z155,Z155⟩,⟨Z1089,(R Z5060 u84 84),Z1089,Z1089⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z5992 u28 28),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6895,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4568 u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1229 u84 84),Z5221,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2318 u61 61),(R Z6196 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,Z7245,Z3422,Z3422⟩⟩,⟨⟨Z626,(R Z4741 u76 76),Z626,Z626⟩,⟨(R Z1603 u93 93),(R Z5489 u115 115),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u80 Z2484 80),Z6430,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3644,(R Z7763 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5790 u107 107) u114 114),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2837,Z6632,Z2837,Z2837⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5796 u107 107) u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2850 u56 56),Z6644,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4158 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1102 u30 30),(R (R Z5067 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),Z6004,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6901,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4582 u124 124),Z387,Z387⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5242 u115 115),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2332,Z6208,Z2332,Z2332⟩,⟨Z3430,(R Z7254 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),(R Z4747 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5495 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),Z6440,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3661,Z7827,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4927,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1921 u102 102),(R (R Z5823 u114 114) u115 115),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6713,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z268,Z4228,Z268,Z268⟩,⟨Z1125,(R Z5120 u84 84),Z1125,Z1125⟩,⟨(R Z2157 u58 58),Z6052,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3254,Z7009,Z3254,Z3254⟩⟩,⟨⟨Z440,(R (R Z4616 u107 107) u124 124),Z440,Z440⟩,⟨Z1388,(R Z5286 u114 114),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6260,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4778 u76 76) u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1668 1),(R Z5621 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2585 u58 58),(R Z6496 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4026 u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u115 115),(R Z5015 u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1984 7),Z5849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4340,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2206,Z6104,Z2206,Z2206⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4654 u115 115),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5312 u124 124),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2415,(R Z6364 u28 28),Z2415,Z2415⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4834 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1706,Z5649,Z1706,Z1706⟩,⟨Z2735,(R Z6536 u28 28),Z2735,Z2735⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,⟨(R Z1070 u93 93),(R Z5040 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6882,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R Z4451 u115 115),Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R Z5183 u84 84) u115 115),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2261,Z6160,Z2261,Z2261⟩,⟨Z3378,Z7155,Z3378,Z3378⟩⟩,⟨⟨Z555,(R (R Z4704 u115 115) u124 124),Z555,Z555⟩,⟨Z1578,(R (R Z5476 u107 107) u115 115),Z1578,Z1578⟩,⟨Z2451,Z6406,Z2451,Z2451⟩,⟨Z3609,(R Z7696 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1845 100),Z5773,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2777 62),Z6580,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z873 26),(R (R Z4903 u76 76) u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u100 Z1866 100),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u120 Z2855 120),Z6664,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4170 u84 84) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5072 u84 84),Z1106,Z1106⟩,⟨(R u57 Z2102 57),Z6012,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4588,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R Z5268 u107 107),Z1361,Z1361⟩,⟨Z2344,Z6216,Z2344,Z2344⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z4758 u76 76) u84 84),Z657,Z657⟩,⟨(R u80 Z1635 80),(R (R Z5501 u115 115) u124 124),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2509 57),(R Z6454 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z4935 u124 124),Z922,Z922⟩,⟨(R u38 Z1926 38),(R Z5828 u115 115),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2939 57),Z6734,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4235 u115 115),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R (R Z5148 u84 84) u107 107),Z1129,Z1129⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,⟨(R Z3258 u128 128),Z7037,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4628 u114 114),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1392,(R Z5292 u114 114),Z1392,Z1392⟩,⟨(R u126 Z2380 126),Z6276,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,Z7503,Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z4803 u76 76),Z696,Z696⟩,⟨(R u1 Z1677 1),(R Z5627 u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2629,Z6506,Z2629,Z2629⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4035 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R (R Z5023 u107 107) u114 114),Z982,Z982⟩,⟨(R u7 Z1992 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6841 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4350 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5167 u84 84) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z500,(R Z4667 u124 124),Z500,Z500⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5437 u114 114),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2425,Z6374,Z2425,Z2425⟩,⟨Z3568,(R Z7590 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R Z4860 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R (R Z5755 u107 107) u114 114),Z1732,Z1732⟩,⟨(R Z2744 u61 61),(R Z6546 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z5045 u114 114) u124 124),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z6888,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4466,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z5189 u84 84),Z1210,Z1210⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6180,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3385,Z7169,Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4715 u124 124),Z599,Z599⟩,⟨Z1588,Z5481,Z1588,Z1588⟩,⟨Z2455,Z6414,Z2455,Z2455⟩,⟨Z3614,(R Z7742 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z811,(R Z4879 u76 76),Z811,Z811⟩,⟨(R u100 Z1849 100),(R Z5778 u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2790 62),Z6592,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R Z4911 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1879 38),(R (R Z5807 u107 107) u115 115),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2866,Z6678,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4182 u84 84) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5096 u84 84) u114 114),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,(R Z6949 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4598 u107 107) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨Z2348,Z6230,Z2348,Z2348⟩,⟨Z3449,Z7289,Z3449,Z3449⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4762 u76 76) u84 84) u114 114),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1643,(R Z5608 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2521 57),Z6464,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,Z4962,Z938,Z938⟩,⟨(R u38 Z1931 38),Z5834,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2949 121),Z6752,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4248 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5153 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z3317,Z7050,Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z4642 u124 124),Z462,Z462⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5299 u114 114),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u126 Z2393 126),Z6292,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7517,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4809 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5632 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6514,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1028 29),Z5029,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u7 Z1997 7),(R (R Z5868 u115 115) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6856,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4362 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,Z6128,Z2245,Z2245⟩,⟨Z3353,(R Z7130 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z519,(R (R Z4686 u114 114) u124 124),Z519,Z519⟩,⟨(R u29 Z1556 29),(R Z5464 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2431,Z6382,Z2431,Z2431⟩,⟨Z3574,(R Z7594 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z788 80),(R Z4864 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1765,(R Z5760 u107 107),Z1765,Z1765⟩,⟨Z2758,(R Z6554 u28 28),Z2758,Z2758⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5050 u115 115),Z1082,Z1082⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5986,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6892,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4562,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1223 120),(R Z5216 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,Z6190,Z2310,Z2310⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩,⟨⟨(R u29 Z615 29),(R Z4730 u124 124),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1600 u93 93),(R Z5486 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6424,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3620,(R Z7751 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z827 1),(R Z4885 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1853 100),Z5785,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6610,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4915 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,(R Z5813 u107 107),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6698,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨Z1119,(R Z5101 u84 84),Z1119,Z1119⟩,⟨Z2141,Z6036,Z2141,Z2141⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6994 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4603 u107 107) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R (R Z5280 u107 107) u115 115),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z6248,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7333 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4767 u76 76) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1654 u128 128),(R Z5615 u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2570,Z6480,Z2570,Z2570⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R (R Z4014 u76 76) u107 107),Z35,Z35⟩,⟨(R Z964 u84 84),(R Z4989 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1940 38),(R (R Z5841 u114 114) u124 124),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2953 121),Z6761,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4332,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z3321,(R Z7085 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),Z4646,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u29 Z1461 29),(R (R Z5305 u115 115) u124 124),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2406,Z6356,Z2406,Z2406⟩,⟨Z3534,(R Z7527 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4829 u76 76) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2723,Z6524,Z2723,Z2723⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5034 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5958,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6869,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4434 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R Z5177 u84 84),Z1193,Z1193⟩,⟨Z2252,Z6138,Z2252,Z2252⟩,⟨Z3372,(R Z7136 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4692 u114 114),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u29 Z1564 29),(R Z5471 u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2443,Z6392,Z2443,Z2443⟩,⟨Z3593,Z7627,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4869 u76 76) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1788 u36 36),(R Z5766 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2769,(R Z6566 u28 28),Z2769,Z2769⟩,Z3821⟩⟩,⟨⟨⟨Z158,(R Z4150 u84 84),Z158,Z158⟩,⟨Z1095,(R Z5063 u84 84),Z1095,Z1095⟩,⟨(R u120 Z2076 120),Z5994,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z3191 62),Z6896,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4570 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5237,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u61 61),Z6198,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3424,(R Z7248 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z629,(R (R Z4742 u76 76) u107 107),Z629,Z629⟩,⟨Z1604,Z5490,Z1604,Z1604⟩,⟨Z2485,Z6432,Z2485,Z2485⟩,⟨Z3645,(R Z7767 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4890 u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),(R (R Z5791 u107 107) u115 115),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2839,Z6634,Z2839,Z2839⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4897 u76 76) u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1862 100),(R Z5798 u107 107),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2851,Z6652,Z2851,Z2851⟩⟩,⟨⟨(R Z166 u36 36),(R Z4162 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1103,(R (R Z5068 u84 84) u115 115),Z1103,Z1103⟩,⟨(R u57 Z2097 57),Z6006,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),Z6909,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4583 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5243,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6210,Z2334,Z2334⟩,⟨Z3433,(R Z7256 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4749 u76 76) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5497 u114 114) u124 124),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),Z6448,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3955 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4929,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1922 u102 102),(R Z5824 u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2920 120),Z6723,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z287,(R Z4230 u114 114),Z287,Z287⟩,⟨Z1126,(R (R Z5121 u84 84) u114 114),Z1126,Z1126⟩,⟨(R Z2159 u58 58),Z6054,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3255,Z7017,Z3255,Z3255⟩⟩,⟨⟨(R u26 Z446 26),(R Z4618 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1389,(R Z5287 u115 115),Z1389,Z1389⟩,⟨(R u62 Z2367 62),Z6264,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z692 80),(R Z4780 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1672 1),(R (R Z5623 u107 107) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6498,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4028 u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5017,Z971,Z971⟩,⟨(R u7 Z1986 7),(R Z5852 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6825,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6108,Z2207,Z2207⟩,⟨Z3328,Z7091,Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z4655 u115 115),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5434 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2417,Z6366,Z2417,Z2417⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4836 u76 76) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z5652 u124 124),Z1712,Z1712⟩,⟨(R Z2740 u61 61),(R Z6538 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4098 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5041,Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z5968,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4454,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5185 u84 84) u115 115) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2264 u36 36),Z6168,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3380,Z7158,Z3380,Z3380⟩⟩,⟨⟨Z561,(R Z4706 u115 115),Z561,Z561⟩,⟨Z1584,(R Z5477 u107 107),Z1584,Z1584⟩,⟨(R Z2452 u107 107),Z6408,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3610,Z7727,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4875 u76 76) u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1846 100),(R (R Z5774 u114 114) u115 115),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6584,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z875 26),(R Z4904 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,(R (R Z5803 u107 107) u114 114),Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z6670,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4171 u84 84) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5089 u84 84),Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z6014,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),(R Z6922 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4590 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5269,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2345,Z6218,Z2345,Z2345⟩,⟨Z3445,Z7278,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1637,(R Z5502 u115 115),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z4953,Z924,Z924⟩,⟨(R u38 Z1927 38),(R (R Z5830 u115 115) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4239,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,(R Z6062 u28 28),Z2183,Z2183⟩,⟨(R Z3259 u128 128),Z7041,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4630 u115 115),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1393,Z5294,Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6278,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z7506,Z3517,Z3517⟩⟩,⟨⟨Z703,(R (R Z4804 u76 76) u107 107),Z703,Z703⟩,⟨(R u1 Z1678 1),Z5628,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2631,Z6508,Z2631,Z2631⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4042 u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5024 u107 107) u115 115),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5859 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4351 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5168 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,Z6120,Z2213,Z2213⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩,⟨⟨Z503,Z4670,Z503,Z503⟩,⟨Z1553,(R Z5438 u115 115),Z1553,Z1553⟩,⟨Z2427,Z6376,Z2427,Z2427⟩,⟨Z3569,(R Z7591 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R Z4861 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),(R (R Z5756 u107 107) u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2748,(R Z6548 u28 28),Z2748,Z2748⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5046 u114 114),Z1076,Z1076⟩,⟨(R u38 Z2032 38),Z5980,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6889,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4554 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R (R Z5192 u84 84) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨Z3386,(R Z7178 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z606,Z4718,Z606,Z606⟩,⟨Z1589,(R Z5482 u114 114),Z1589,Z1589⟩,⟨Z2456,Z6416,Z2456,Z2456⟩,⟨Z3615,(R Z7743 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z4882 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5781 u115 115) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6600,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),(R (R Z4912 u84 84) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1885,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1885,Z1885⟩,⟨(R Z2877 u115 115),Z6680,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4183 u84 84) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R Z5097 u84 84) u115 115),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3228,(R Z6961 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4599 u107 107) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5277 u107 107),Z1372,Z1372⟩,⟨(R u62 Z2351 62),Z6232,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,Z7291,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4763 u76 76) u84 84) u115 115),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1644 80),Z5610,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2550 121),Z6468,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3992 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z4965,Z940,Z940⟩,⟨(R u38 Z1936 38),(R Z5837 u124 124),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2950 121),Z6753,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4318,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,⟨Z3318,Z7052,Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z4643 u124 124),Z473,Z473⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5301 u114 114) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3525,(R Z7523 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4811 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5636 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6516,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1032 29),(R Z5030 u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2007 71),(R Z5871 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),(R Z4364 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R Z5173 u84 84) u115 115),Z1177,Z1177⟩,⟨Z2246,(R Z6130 u28 28),Z2246,Z2246⟩,⟨Z3355,(R Z7132 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4687 u114 114) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u29 Z1557 29),Z5466,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4866 u76 76) u124 124),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1779,Z5761,Z1779,Z1779⟩,⟨Z2761,(R Z6556 u28 28),Z2761,Z2761⟩,Z3806⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨Z1086,(R Z5052 u124 124),Z1086,Z1086⟩,⟨(R u120 Z2064 120),Z5988,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6893,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4564,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),Z5218,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2313,Z6192,Z2313,Z2313⟩,⟨Z3413,Z7224,Z3413,Z3413⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4733 u76 76) u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1601 u93 93),Z5487,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6426,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3627,(R Z7753 u28 28),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4887 u76 76) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5788 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2825,Z6614,Z2825,Z2825⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4917 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1914,(R (R Z5816 u107 107) u124 124),Z1914,Z1914⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6700,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u38 Z263 38),Z4216,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1121,(R Z5117 u84 84),Z1121,Z1121⟩,⟨Z2149,Z6040,Z2149,Z2149⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6995 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5283 u107 107) u124 124),Z1379,Z1379⟩,⟨(R u62 Z2360 62),Z6252,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z683,(R Z4774 u76 76),Z683,Z683⟩,⟨Z1659,(R Z5618 u107 107),Z1659,Z1659⟩,⟨Z2579,Z6484,Z2579,Z2579⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4018 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5012 u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u38 Z1949 38),(R Z5842 u114 114),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2954 121),Z6763,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4334 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,Z6086,Z2200,Z2200⟩,⟨Z3322,Z7087,Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4648,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5306 u115 115),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,⟨Z3545,(R Z7528 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4830 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5642 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2729,Z6530,Z2729,Z2729⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,(R Z5036 u114 114),Z1050,Z1050⟩,⟨(R u71 Z2016 71),Z5960,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6870,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4445 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1194,(R (R Z5179 u84 84) u114 114),Z1194,Z1194⟩,⟨Z2254,Z6144,Z2254,Z2254⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R Z4695 u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u29 Z1566 29),(R Z5473 u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2448 u107 107),Z6400,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3594,(R Z7646 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1790 u36 36),(R Z5768 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2770,(R Z6568 u28 28),Z2770,Z2770⟩,Z3822⟩⟩,⟨⟨⟨Z162,(R Z4151 u84 84),Z162,Z162⟩,⟨(R Z1098 u30 30),(R (R Z5064 u84 84) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6897,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4571 u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5239,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2321 u61 61),Z6200,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z4743 u76 76),Z632,Z632⟩,⟨(R Z1605 u93 93),(R Z5492 u124 124),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u80 Z2487 80),Z6434,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3647,Z7798,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5792 u107 107),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2842,Z6636,Z2842,Z2842⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4899 u76 76) u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5800 u107 107) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u120 Z2853 120),Z6656,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4166 u84 84) u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1104,(R Z5069 u84 84),Z1104,Z1104⟩,⟨(R u57 Z2099 57),Z6008,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),Z6911,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4584 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5245 u124 124),Z1341,Z1341⟩,⟨Z2336,Z6212,Z2336,Z2336⟩,⟨Z3437,Z7266,Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4751 u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5498 u114 114),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2501 u128 128),Z6450,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3966 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4930,Z919,Z919⟩,⟨Z1923,(R (R Z5826 u114 114) u124 124),Z1923,Z1923⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6725,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z290,(R Z4232 u114 114),Z290,Z290⟩,⟨Z1127,(R Z5123 u84 84),Z1127,Z1127⟩,⟨(R Z2161 u58 58),Z6056,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3256,Z7023,Z3256,Z3256⟩⟩,⟨⟨(R u26 Z452 26),(R Z4619 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1390,Z5288,Z1390,Z1390⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6268,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3503,Z7501,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4782 u76 76) u124 124),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,Z6500,Z2625,Z2625⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u76 76) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5019 u124 124),Z973,Z973⟩,⟨(R u7 Z1987 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),(R Z6829 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4346 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2208,Z6114,Z2208,Z2208⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨Z497,Z4660,Z497,Z497⟩,⟨(R u126 Z1542 126),Z5435,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z6368,Z2418,Z2418⟩,⟨Z3564,(R Z7588 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1718 38),(R Z5753 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2741 u61 61),(R Z6542 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4100 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u93 93),(R (R Z5042 u114 114) u115 115),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4462 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R Z5186 u84 84) u115 115),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2266 u36 36),Z6172,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3382,Z7159,Z3382,Z3382⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4707 u115 115),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1585,(R (R Z5479 u107 107) u124 124),Z1585,Z1585⟩,⟨(R Z2453 u107 107),(R Z6410 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3611,(R Z7737 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4876 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5775 u114 114),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u62 Z2781 62),Z6586,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z4906 u84 84),Z877,Z877⟩,⟨(R u38 Z1873 38),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2860 120),Z6672,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4174 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z6923,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4592 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5271 u114 114),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2346,Z6222,Z2346,Z2346⟩,⟨Z3446,Z7279,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4760 u76 76) u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1638 80),(R Z5504 u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),Z6460,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3978 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z4957 u107 107),Z926,Z926⟩,⟨(R u38 Z1928 38),(R Z5831 u115 115),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2945 57),Z6737,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4240,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2185,(R Z6064 u28 28),Z2185,Z2185⟩,⟨(R Z3260 u128 128),(R Z7043 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4631 u115 115),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5296 u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z6280,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z4805 u76 76),Z705,Z705⟩,⟨Z1680,(R Z5630 u124 124),Z1680,Z1680⟩,⟨Z2632,Z6510,Z2632,Z2632⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4043 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1025 29),(R Z5025 u107 107),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u7 Z1995 7),(R (R Z5862 u114 114) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4354,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5170 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6124,Z2242,Z2242⟩,⟨Z3351,(R Z7108 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4674 u114 114) u115 115),Z514,Z514⟩,⟨(R u29 Z1554 29),Z5439,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2429,Z6378,Z2429,Z2429⟩,⟨Z3570,(R Z7592 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4862 u76 76) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1753 100),(R Z5757 u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2755,(R Z6550 u28 28),Z2755,Z2755⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5047 u115 115),Z1077,Z1077⟩,⟨(R u38 Z2045 38),Z5982,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6890,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4556 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),Z5209,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,Z6184,Z2299,Z2299⟩,⟨Z3388,(R Z7205 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u29 Z609 29),Z4720,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1597,(R Z5483 u115 115),Z1597,Z1597⟩,⟨Z2459,Z6418,Z2459,Z2459⟩,⟨Z3616,(R Z7749 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4883 u76 76) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1851 100),(R Z5782 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6602,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),(R Z4913 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1888,(R (R Z5810 u107 107) u115 115),Z1888,Z1888⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6688,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4184 u84 84) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5098 u84 84),Z1114,Z1114⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3229,(R Z6972 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4600 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5278 u107 107),Z1373,Z1373⟩,⟨(R u62 Z2354 62),Z6240,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R Z7310 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4764 u76 76) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1646 80),(R Z5611 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2551 121),Z6472,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z4985 u114 114),Z942,Z942⟩,⟨(R u38 Z1937 38),(R (R Z5838 u114 114) u115 115),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2951 121),(R Z6754 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4319,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5156 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6078,Z2194,Z2194⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z4644 u124 124),Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5302 u114 114),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2402,Z6352,Z2402,Z2402⟩,⟨Z3527,(R Z7524 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R Z4812 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5638 u114 114) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,Z6518,Z2719,Z2719⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1038 29),(R Z5031 u115 115),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2010 71),Z5954,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z6858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4366,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5174 u84 84),Z1182,Z1182⟩,⟨Z2248,(R Z6132 u28 28),Z2248,Z2248⟩,⟨Z3357,(R Z7133 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4688 u114 114) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,(R Z5467 u114 114),Z1559,Z1559⟩,⟨Z2437,Z6386,Z2437,Z2437⟩,⟨Z3589,Z7605,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z798 80),(R Z4867 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1782,(R Z5762 u114 114),Z1782,Z1782⟩,⟨Z2766,(R Z6558 u28 28),Z2766,Z2766⟩,Z3809⟩⟩,⟨⟨⟨Z153,(R Z4131 u84 84),Z153,Z153⟩,⟨Z1088,(R Z5058 u84 84),Z1088,Z1088⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5990 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6894,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4566 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),(R Z5220 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2316 u61 61),(R Z6194 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,Z7234,Z3417,Z3417⟩⟩,⟨⟨Z621,(R Z4736 u76 76),Z621,Z621⟩,⟨(R Z1602 u93 93),(R Z5488 u114 114),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2481,Z6428,Z2481,Z2481⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z843 65),(R Z4888 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1855 100),(R Z5789 u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2836,Z6626,Z2836,Z2836⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3895 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4919 u84 84) u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1919 u102 102),(R Z5817 u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2914 120),Z6706,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4220 u107 107),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1123,(R (R Z5118 u84 84) u107 107),Z1123,Z1123⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6996 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4614 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5284 u107 107),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6254 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3489,Z7494,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4775 u76 76) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R (R Z5619 u107 107) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6492,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4020 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z5013,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1977,(R (R Z5845 u115 115) u124 124),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4336 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2202,Z6092,Z2202,Z2202⟩,⟨Z3323,Z7088,Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4650 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5308 u124 124),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2409,Z6360,Z2409,Z2409⟩,⟨Z3546,(R Z7530 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4831 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5645 u115 115) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z6532,Z2731,Z2731⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z5037 u115 115),Z1053,Z1053⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6878,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4446 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R (R (R Z5181 u84 84) u114 114) u124 124),Z1199,Z1199⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨Z548,(R (R Z4702 u115 115) u124 124),Z548,Z548⟩,⟨(R u29 Z1568 29),(R Z5474 u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2449 u107 107),Z6402,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3595,(R Z7651 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1791,Z5770,Z1791,Z1791⟩,⟨Z2771,Z6572,Z2771,Z2771⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4154 u84 84) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1100 u30 30),(R Z5065 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z6898,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4575,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5240,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,Z6202,Z2323,Z2323⟩,⟨Z3427,(R Z7252 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),(R Z4744 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z6436,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3649,Z7802,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4893 u76 76) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),(R (R Z5794 u107 107) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2848 u56 56),Z6638,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37768 ok37768)
